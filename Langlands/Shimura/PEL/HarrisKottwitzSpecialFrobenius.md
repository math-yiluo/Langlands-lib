# Frobenius on the geometric special fibre of a place model

Section 5 of Kottwitz's *On the λ-adic representations associated to some
simple Shimura varieties* (Invent. Math. 108, 1992, p. 661) passes from geometric
Frobenius on generic cohomology to a trace on the special fibre. The scheme
comparison here identifies the Frobenius morphisms on the special fibre used
by the finite-place specialization isomorphism.

For a place model over the local ring `O`, `placeResidueField_card` identifies
the cardinality of its residue field `k` with the norm of the place ideal. The
proof compares the two localizations at that ideal and uses the isomorphism
between the quotient by the maximal ideal and the residue field of the
localization. The resulting cardinality is denoted by `q`.

`placeGeometricSpecial_isPullback` identifies the geometric special fibre as
the pullback of `placeClosedFibre` to the residue closure of the local algebraic
closure. The proof pastes the original squares over `O` and the integers of
the local algebraic closure, then factors the composite geometric point
through `Spec k`. The local residue action fixes `k` because it comes from an
automorphism of the integers of the local algebraic closure over `O`.

`placeGeometricSpecialFrobenius` base changes the `j`-th power of the closed
fibre's `q`-power Frobenius. The theorem
`placeGeometricSpecialMap_comp_absoluteFrobenius` identifies it with the
composite of the geometric residue action and the absolute `q^j`-power
Frobenius. On the closed fibre projection the identity follows from
naturality of absolute Frobenius. On the residue closure projection the
absolute Frobenius is the inverse of the geometric residue action by the
power formula on the residue closure.
