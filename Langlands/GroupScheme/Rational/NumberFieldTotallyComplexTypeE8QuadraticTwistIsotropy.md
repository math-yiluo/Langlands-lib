# Isotropy of quadratic twists of type E₈ over totally complex number fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropy`.

The module states one proposition and proves it together with a proposition of the module
`Rational/NumberFieldTotallyComplexTypeE8CyclicReduction`.

- `NotAnisotropicClosedGmStatement`: for every field `k` and every group scheme `H` over
  `Spec k`, if `H` is not anisotropic (`¬ IsAnisotropic H`, that is, `splitRank H ≠ 0`),
  then there is a homomorphism `μ : 𝔾_m ⟶ H` that is a closed subgroup. No hypothesis
  on `H` (affine, finite type, smooth) is made. The theorem
  `exists_isClosedSubgroup_gm_of_not_isAnisotropic` proves it with `k` and `H` implicit,
  and `notAnisotropicClosedGm` proves the proposition itself.
- `numberFieldTotallyComplexTypeE8QuadraticTwistIsotropy` proves
  `NumberFieldTotallyComplexTypeE8QuadraticTwistIsotropyStatement`: a twist `H` of a
  quasi-split simply connected group `G` of type `E_8` over a totally complex number field
  `K`, by a cocycle on a quadratic Galois cover `Spec L → Spec K` acting by conjugation,
  contains a closed copy of `𝔾_m`.

## Origin of the proposition

`NotAnisotropicClosedGmStatement` is a consequence of the definitions of the module
`Rational/SplitTorus`: the split rank of `H` is the supremum of the cardinalities of the
finite index types `I` with a closed subgroup `𝔾_m^I ⟶ H`, and `H` is anisotropic when the
split rank is zero (the convention of Borel–Tits 4.23). A nonzero split rank is therefore
witnessed by a closed split torus `𝔾_m^I` with `I` nonempty, and a coordinate line of it
is a closed copy of `𝔾_m`. It converts the form `¬ IsAnisotropic H` in which the isotropy
theorems of the Library are stated into the form "contains a closed copy of `𝔾_m`" used
by `IsotropicTwistSplitLineReductionStatement` and by the twist isotropy propositions.

## Proofs

`exists_isClosedSubgroup_gm_of_not_isAnisotropic`. By `isAnisotropic_iff`, a group that
is not anisotropic has a closed subgroup `i` from a split torus `𝔾_m^I` with `I`
nonempty. For `a ∈ I`, the coordinate inclusion `splitTorus.single` of `𝔾_m` into `𝔾_m^I`
has the coordinate projection `splitTorus.proj` as a retraction
(`splitTorus.single_comp_proj`), so it is a closed subgroup by
`LinearKernelTower.isClosedSubgroup_of_section`. Its composite with `i` is a closed copy
of `𝔾_m` in `H`.

`numberFieldTotallyComplexTypeE8QuadraticTwistIsotropy`. The local identification `φ`
gives an isomorphism of `G` and `H` over `L` (`LocalGroupIso.toBaseChangeIso`). Simple
connectedness of `G` passes to its base change and back along this isomorphism
(`isSimplyConnectedFieldExtension`, `IsSimplyConnected.of_iso`,
`isSimplyConnected_fieldExtension_iff`), so `H` is simply connected, and
`titsIndexExistence` gives actual Tits index data `dH` of `H`. Since the Dynkin diagram of
`E_8` has no nontrivial symmetry (`CartanENumbering.rigid_eight`), the star action of `G`
is trivial, and `LocalGroupIso.exists_inner_numbering_of_conjugation` numbers the actual
simple vertices of `H` by `CartanMatrix.E 8`. By `quasiSplitTypeE8Splitting`, `G` has a
split maximal torus `S`; its base change to `L` is a split maximal torus of the base change
of `G` (`maximalTorusBaseChange`), and its image under the isomorphism over `L` is a split
maximal torus of the base change of `H`. So `H` is simply connected, numbered by
`CartanMatrix.E 8`, and split over the quadratic extension `L`. The theorem
`numberFieldTotallyComplexTypeEQuadraticSplitIsotropy` (module
`Rational/NumberFieldTotallyComplexTypeEQuadraticSplitIsotropy`) with `n = 8` shows that
`H` is not anisotropic, and the first theorem gives the closed copy of `𝔾_m`.

## Source

The isotropy is Lemma 6.31 of V. Platonov and A. Rapinchuk, *Algebraic Groups and Number
Theory* (1994), printed pp. 379–380, registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory`, applied as in the conclusion of
Section 6.8 for `p = 2` (printed pp. 381–382) to the twist of the split group by a
quadratic cocycle, which is split over the quadratic extension.
