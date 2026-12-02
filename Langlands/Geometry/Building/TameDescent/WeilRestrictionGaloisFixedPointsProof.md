# Galois fixed points of the Weil restriction

`Langlands.Geometry.Building.weilRestrictionGaloisFixedPoints` proves
`WeilRestrictionGaloisFixedPointsStatement`. Let \(l/k\) be finite Galois and
let \(G\) be an affine group scheme locally of finite type over \(k\). The action
on \(W = R_{l/k}(G_l)\) is coefficient conjugation, and the unit
\(c \colon G \to W\) represents its fixed points on all test schemes over \(k\).
Under the given rational-point equivalence, the action is coefficient
conjugation on \(G(l)\) and the unit induces scalar extension \(G(k) \to G(l)\).
[Statement](WeilRestriction.md)

In the proof of Theorem 12.9.2 of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), printed p. 464 (PDF p. 495), the authors use this fixed-group
identity over \(K\) for \(H_K = R_{L/K}(G_L)\) and
\(\Theta = \operatorname{Gal}(L/K)\). The construction here uses the
functor-of-points argument for a finite Galois field extension. The authors'
*Corrections and additions* of 1 November 2024, Chapter 12 (PDF pp. 47–48),
leave that step of Theorem 12.9.2 unchanged. The retained literature IDs are
`kaletha-prasad-2023-bruhat-tits-new-approach` and
`kaletha-prasad-2024-corrections`.

## The action

The proof uses `AffineWeil.unitBaseChange k l G`, which is definitionally
equal to `baseChanged k l G`. On a commutative \(k\)-algebra \(A\),
`AffineWeil.unitGroundPointsEquiv` identifies \(W(A)\) with
\(G(l\otimes_k A)\), and `AffineWeil.unitGaloisAction_groundPoints` identifies
the endomorphism indexed by \(\sigma\) with the map on points induced by
\(b\otimes a \mapsto \sigma(b)\otimes a\).
The inverse of the automorphism indexed by \(\sigma\) is the one indexed by
\(\sigma^{-1}\). The group homomorphism `unitGaloisAutHom` bundles these
automorphisms using the composition law for coefficient conjugation.
[Coefficient conjugation on the Weil restriction](../../../TraceFormula/AdelicGroupAutomorphism.md)

## Fixed points on test schemes

`AffineWeil.isClosedImmersion_unit_of_field` makes the underlying scheme map
of `AffineWeil.unit` a closed immersion. `Over.mono_of_mono_left` then gives
the monomorphism over \(k\). For affine tests,
`AffineWeil.mem_range_unit_iff_galois_fixed` supplies the image criterion
from Galois descent on the coefficients, where the invariant tensors are
the image of \(A\) under \(a \mapsto 1\otimes a\).
[Tensor-valued descent](../../../GroupScheme/TensorGaloisPoint.md)

`unit_comp_unitGaloisAction` applies the affine criterion to the unit on
the affine presentation of \(G\). Cancelling the presentation isomorphism
shows that every automorphism fixes the unit, so every point factoring
through it is fixed. For the converse, `exists_lift_of_isAffine` uses an
affine presentation of the test scheme to find a factorization of a fixed
point. `exists_lift` applies this on each member of the test scheme's affine
open cover. By `SubgroupFunctor.mem_range_iff_openCover`, the
monomorphism makes the local factorizations agree on overlaps and they
glue to a factorization over the whole test scheme.
[Gluing factorizations](../../../GroupScheme/SubgroupFunctor/ZariskiLocality.md)

## Rational points

`baseChangeCoeffEquiv_rationalPointsEquiv` compares the two descriptions of a
rational point of \(W\) as a point of \(G(l)\). It expands the rational-point
equivalence at \(A=k\), identifies the two base-change comparisons via the
first pullback projection, and uses `affinePointsBaseChangeMulEquiv_naturality`
for the multiplication isomorphism \(l\otimes_k k \to l\),
\(b\otimes a \mapsto b\,a\). This isomorphism intertwines the tensor
coefficient action with \(\sigma\), as checked on pure tensors. Its composite
with \(k \to l\otimes_k k\), \(a\mapsto 1\otimes a\), is the scalar inclusion
\(k\to l\) by uniqueness of the \(k\)-algebra map from \(k\).
`rationalPointsEquiv_unitGaloisAction` and `rationalPointsEquiv_unit` transfer
these calculations to `rationalConjugate` and `rationalExtend` under
`weilRationalPointsEquiv`.
[Rational points of the Weil restriction](../../../GroupScheme/Rational/AffineWeilPoints.md)
