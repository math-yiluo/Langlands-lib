# Local generators for the twisted sheaf

`NodalNormalization.hasLocalUnits` proves the local unit condition
for `Pinching.K` on \(X\times_k T\) when \(X\to\operatorname{Spec} k\)
is separated and the twists \(w_e\) are global units on \(T\).

On an affine open \(V\subseteq X\), each component preimage is affine.
Evaluation at a rational branch on that preimage is surjective onto
\(k\), with kernel the maximal ideal of the branch point. The distinct
branch points yield pairwise comaximal kernels. Chinese remainder
interpolation produces component functions \(h_j\) with value \(1\) at
the true branch of node \(j\) and \(0\) at every other branch over \(V\).
Pull these functions to the product with \(T\). There the functions
\(1+\sum_j h_j(w_j-1)\) have branch values \(1\) on the false branches
and \(w_e\) on the true branches. Use the same construction for
\(w^{-1}\).

The product of the two families has value \(1\) at both branches of
each node. By the equalizer it comes from a function \(f\) on \(V\times_k T\).
The basic open of \(f\) contains each node section over \(V\), and on
every component preimage in that open the two factors are units.
The original lift for \(w\) is therefore a section of the twisted
module with unit components near any point of a node section.

Each node map is a section of the separated projection to \(T\), so
its image is closed. Their finite union has open complement, on which
the constant family \(1\) supplies a section with unit components.
This gives the local freeness part of line bundle gluing by explicit
generators for the nodal equalizer.
[Twisted modules](Basic.md) · [Function equalizer](BaseChange.md)
