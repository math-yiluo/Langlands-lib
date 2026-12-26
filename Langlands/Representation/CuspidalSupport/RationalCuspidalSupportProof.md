# From Jacquet vanishing to compact coefficient support

`Langlands.Aubert.General.RepresentedParabolic.rationalCuspidalSupport`
proves `RationalCuspidalSupportStatement`, imported from
`Langlands.Representation.CuspidalSupport.RationalCuspidalSupportStatement`.
The field is any nonarchimedean local field, the group is connected reductive,
and the smooth representation has complex coefficients. Irreducibility enters
only in the fixed-space assertion.

## Ordinary and normalized vanishing

`trivialLocalization_subsingleton_iff` rewrites the relation submodule by
`Jacquet.Localization.relations_one`. The two quotients are then identical.
In `hasZeroProperJacquetCoinvariants_iff_properRationalJacquetVanishing`,
the range on rational points of the composite radical inclusion is the value
of the subgroup functor range at the base. `range_ne_top_iff_not_isIso`
identifies the two properness tests for a parabolic inclusion. Together these
facts compare the ordinary condition with
`Langlands.Plancherel.ProperRationalJacquetVanishing`.

The module `Langlands.Representation.CuspidalSupport.RationalJacquetVanishing`
provides the comparisons in `Langlands.CuspidalSupport`. The theorem
`properRationalJacquetVanishing_iff_isCuspidal` passes to the standard family
for the specified maximal split torus and generic cocharacter.
`isCuspidal_iff_standardCoinvariants` takes the underlying quotients of the
normalized Jacquet objects. The normalization affects the Levi action only.
An index differs from the whole finite set of simple roots exactly when
some root is missing. The two implications also apply to the empty simple
system. This proves the equivalence with ordinary standard vanishing.

## Compactness of the quotient image

For a smooth coefficient $f(g)=\ell(A(g)x)$ on a topological group $H$, take
an open subgroup $K$ fixing $x$ and write $q:H\to H/Z(H)$ for the quotient.
Suppose $q(g)$ is outside the image of the nonzero locus. Its neighborhood
$q(gK)$ is open because the quotient map is open. If $q(h)=q(a)$ with
$h\in gK$ and $f(a)\ne 0$, put $k=g^{-1}h\in K$. Then
$$q(ak^{-1})=q(g),\qquad f(ak^{-1})=f(a)\ne 0,$$
contradicting the choice of $g$. This proves
`isClosed_coefficientSupportModCenter`. If the support lies in $C Z(H)$ for
compact $C$, its image lies in $q(C)$ since $q$ kills the center. It is a
closed subset of a compact set, proving
`isCompact_coefficientSupportModCenter_of_subset`.

For $H=G(F)$ the theorem `isCompact_coefficientSupportModCenter` uses
`properRationalJacquetVanishing_iff_isSupercuspidal` and the forward direction
of `supercuspidalCoefficientCriterion`, imported from
`Langlands.Representation.CuspidalSupport.SupercuspidalCoefficientCriterionProof`.
This gives exactly the containment in $C Z(H)$ used above. Its forward proof
`coefficients_compactModCenter_of_isSupercuspidal` uses the positive Cartan
cover `rationalPositiveCartanCover`, the bound
`exists_rational_compact_translate_pairing_bound` from
`Langlands.Representation.Aubert.General.RationalCuspidalCartanBound`, and
`cartanDetectionModulo_center` from
`Langlands.Representation.Aubert.General.RationalCartanCentralSupport`.
It needs neither descent of the coefficient norm nor a unitary central
character. `isCompact_iUnion` gives compactness of the entire finite union,
including the empty union.

## Fixed vectors and structural inputs

`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` from
`Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof` gives
finite generation over $\mathbb C$ for each open subgroup's fixed vectors,
which is finite dimensionality. This implication holds for every irreducible
smooth representation in the stated setting.

Both imported results use
`Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
The rational point topology is `RationalPointFamily.pointTopology`. Affineness
and smoothness come from connected reductivity. The local-field Hausdorff
property and local compactness of the rational points follow from
`BruhatTits.localField_t2Space` and `rationalPoint_locallyCompactSpace`.
`Plancherel.rationalPoints_nonarchimedeanGroup` from
`Langlands.Representation.Plancherel.RationalTwistStabilizer` supplies the
open-subgroup basis. No additional geometric or topological input is assumed.

For the source statements see Henniart and Vignéras, arXiv:2010.06462v3,
Proposition 3.10 (pp. 9–10), Definition 4.1 (p. 15) and Proposition 4.10(ii),
(iv) (pp. 16–17), and Renard, *Représentations des groupes réductifs
p-adiques*, VI.2.1–2 (pp. 137–140). The closed-image argument gives the
precise compact set in the quotient for the joint support.
