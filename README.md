# Unique rigid allocation of separator edges

## Original statement

Exactly one allocation makes both augmented sides generically rigid in dimension $d$. For this allocation each side on $m$ vertices admits the same completion rule and has $dm-\binom{d+1}2$ edges.

## Source or original work

Oren Dubin and Yuval Peled, arXiv 2612.01128v1, Lemma 3.4.

## Definitions and assumptions

Let $d\ge2$. A simple graph on $n\ge d+2$ vertices with $dn-\binom{d+1}2$ edges admits completion by adding one edge at a time to form a new $K_{d+2}$. Fix two proper vertex subsets covering the graph, meeting in a set $S$ of $d$ vertices, with no cross edges outside $S$. Allocate all missing edges inside $S$ between the two induced sides.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 7, Lemma 3.4

Lemma 3.4. Suppose Gis minimally Kr-weakly saturated. For the fixed S-decomposition
U1,U2, there is a unique partition F1,F2 of the missing edges on S for which both graphs
Gi = G[Ui] + Fi are d-rigid. For this partition, both graphs are minimally Kr-weakly
saturated.
