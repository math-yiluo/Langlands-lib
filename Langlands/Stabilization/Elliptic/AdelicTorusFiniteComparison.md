# Comparing the finite local pairing with adelic reduction

Fix a torus \(T/F\), a finite place \(v\), and a globally fixed character
\(\kappa\) of the geometric cocharacter lattice. Suppose that a local
class \(y\) pairs with \(\kappa\) to give \(r\) in the sense of `PairsAt`.
For the specified embeddings, `TorusTransfer.finite_comparison_at` constructs
an adelic cocycle with component \(y\) at \(v\) and trivial cohomology class
at every other place. Its reduction modulo the diagonal has
`HasAdelicTorusValue` equal to \(r\) at \(\kappa\).
For the standard embeddings, `finite_comparison` records the conclusion in
the subgroup `graph` used in `AdelicTorusAssembly`.

## Proof

Choose a finite Galois splitting field \(E/F\) and complete it at the
place \(q\) induced by the embedding at \(v\). Write \(L=F_v\) and
\(P=E_q\). Base change along the two field towers shows that \(P\)
splits the local torus.

The two constructions of the pairing must use the same fundamental
class. In `common_cocycle`, `finiteInvariantStatement` supplies a class
with the required local invariant, and surjectivity of
`CompletionUnitCocycle.cohomologyClass` gives a representative. The
comparison `finiteInvariant_unitsTowerMap` together with the identification
of the relative and continuous maps shows that this representative also
has the normalization used by the local class formation.

Apply `finite_norm` with this cocycle to get a cocharacter \(u\) over
\(P\) with norm zero and character value \(r\), together with a cocycle
representing the local class by the explicit product of evaluations.
The cocharacter chart and the bijective extension maps for split tori
give a matching cocharacter \(x\) over \(E\). For each automorphism of
\(P/L\), `match_action` compares the action on \(u\) with that of its
restriction on \(x\) by lifting the automorphism to the algebraic closure
and using equivariance of the chart and extension maps. Summing gives the
norm condition in `match_norm`. The same comparison applied to individual
evaluations and then to their product gives `match_product`.

Finally `finite_single` applied to \(x\) and the common cocycle gives
the adelic cocycle and triviality away from \(v\). The character identity
in `PairsAt` identifies its reduced value with \(r\). At \(v\),
`match_product` identifies the projected points with the local cocycle
after the change of point coordinates. Transport back by [`local_of_intrinsic_projected`](AdelicTorusRealComparison.md)
therefore gives the prescribed class \(y\).
