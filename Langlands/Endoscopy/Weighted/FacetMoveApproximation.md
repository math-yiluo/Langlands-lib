# Tame approximation preserving rational moves

`Move.MatrixGrid` requires all matrices comparing the original chart to its
rechart by a rational move, and their inverses, to have their finite entry
valuations on one grid. Suppose `C.Realizes t` and `(C.rechart g).Realizes s`,
with coordinates given on both charts. Then `exists_matrixGrid` yields a
positive denominator prime to $p = \operatorname{ringChar} k$ for the matrix
grid and both coordinate grids. It multiplies the denominator from
`FacetMoveMatrix` by the denominators of the rational coordinates at both
ends. This also verifies that all transport shifts have tame denominators.

`Move.Approximation C e v w x y` combines the two ordered adjustments of
`FacetMoveNearby` with equality of character height displacements from
`FacetMoveHeights`. Tameness of $x,y$ is a separate conclusion of the
existence theorem. Given an approximation, `Approximation.transfer` requires
only that both charts realize the same transport. The ordered adjustments
are unchanged, and `SameHeight.transfer` supplies the character condition.

The following three results assume `WaldspurgerGood N p`,
`Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy W`, `C.Realizes t`, a transporter
$g$ fixed by the subgroup fixing the tame field, and `MatrixGrid C g e`
with $p \nmid e$.

Given a rational move `C.CarriesTo g v w n`, `MatrixGrid.links` uses the
split model and its origin model to apply `Move.tight_link` in both
directions. The rational element is Galois fixed, so the two elements to
which this lemma is applied are fixed over the tame field as well.

`exists_approximation` additionally assumes $e > 0$, the two position
equations `t.Position v` and `s.Position w`, tame denominators for every
shift of both transports, and one rational move from $v$ to $w$. It uses
its two links in `Wild.nearby_pair`. The result has tame root values.
`Move.representatives` replaces these positions by fully tame ones with
the prescribed height difference. The adjustments survive this step because
they depend only on root values.

Given an approximation and the common hypotheses above,
`Approximation.carries_iff` tests each rational element in both directions using the
matrix criterion. The grid cuts transfer bounds from the new positions to
the old. For the reverse implication, `MatrixGrid.links` uses the common
hypotheses for this chart and the original move under consideration. Its
links ensure that even entries attaining equality preserve the bound.
Equality of height differences gives the other part of `Chart.CarriesTo`.
