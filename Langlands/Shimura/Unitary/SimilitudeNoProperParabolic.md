# The division similitude group has no proper rational parabolic subgroup

Let `k` be an infinite field and `A` a nonzero finite-dimensional `k`-algebra
in which every nonzero element is a unit, with basis `b` and involution `σ`.
Let `G = groupScheme b σ` be the similitude group scheme of `σ`
(`Langlands.Shimura.Unitary.RationalGroupScheme`), with points
`G(S) = { (g, c) ∈ (S ⊗_k A)ˣ × Sˣ : g σ(g) = c }` over a commutative
`k`-algebra `S`. Its centre contains the scalar torus
`scalarTorus b σ : 𝔾_m → G`, `z ↦ (z, z²)`
(`Langlands.Shimura.Unitary.SimilitudeScalarTorus`).

This module proves that such a `G`, if it is connected reductive, has no
proper parabolic subgroup over `k`. This is the familiar fact that the
similitude group of a division algebra with involution is anisotropic modulo
its centre. The connected reductive hypothesis is used through the dynamic
description of parabolics (Milne, *Algebraic Groups*, Theorem 25.1) and cannot
be dropped: for `k = ℚ`, `A = ℚ(√2)` and `σ = id`, the group is
`𝔾_m × μ₂` over `k̄`, its scalar torus is a Borel subgroup in the Library's
sense, and the rational parabolic it defines is proper. For a division datum of
the Harris setting whose similitude group `GG` is connected reductive, it
follows that every vector of `L²(A_G GG(ℚ) \ GG(𝔸))` is cuspidal.

## Statements

In the namespace `Langlands.Shimura.AlgebraInvolution.SchemeModel`, with
`hdiv : ∀ a : A, a ≠ 0 → IsUnit a`:

* `isCentral_cocharacter b σ hdiv χ`: every cocharacter
  `χ : 𝔾_m ⟶ G` over `k` is central (`Langlands.GroupScheme.IsCentral`:
  on every test scheme its points land in the centre of `G`).
* `dynamicParabolic_eq_top b σ hdiv χ`: for every such cocharacter the
  dynamic parabolic subgroup functor `Dynamic.parabolic χ = P_G(χ)` is all
  of `G`.
* `parabolicFunctor_eq_top b σ hdiv hG P`: if `G` is connected reductive,
  every rational parabolic subgroup functor `P : ParabolicFunctor G` (the
  range, on every test scheme, of a parabolic subgroup of `G` over `k`) is
  `⊤`.
* `isEmpty_properRationalParabolic b σ hdiv hG`: if `G` is connected
  reductive, the type `ProperRationalParabolic G` of rational parabolic
  subgroup functors different from `⊤`
  (`Langlands.Automorphic.GroupSchemeParabolicRadicals`) is empty.

In the namespace `Langlands.Shimura.CentralSimpleUnitaryData`, for
`D : CentralSimpleUnitaryData E K A n` (`Langlands.Shimura.Unitary.CMData`)
with `hD : D.IsDivision` (every nonzero element of `A` is a unit,
`Langlands.Shimura.Unitary.DivisionCondition`) and
`hG : IsConnectedReductive D.rationalGroupScheme`:

* `D.isEmpty_properRationalParabolic hD hG`: the similitude group
  `GG = D.rationalGroupScheme` over `ℚ` has no proper rational parabolic
  subgroup functor.
* `D.canonicalFullAEL2CuspidalSubmodule_eq_top hD hPD hG`: for every proof
  `hPD` of `ParabolicDynamicStatement`, the cuspidal subspace
  `canonicalFullAEL2CuspidalSubmodule ℚ GG centralSplitTorusCharacter hPD hG`
  of `L²(A_G GG(ℚ) \ GG(𝔸))` for the canonical measure
  (`Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2`) is the
  whole space. The canonical measure `canonicalMeasure ℚ GG` is the
  restriction quotient measure on the chosen split component
  (`Langlands.Global.AdelicRestrictionSplitCentreCanonical`).
  `centralSplitTorusCharacter` is the theorem of
  `Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof` that enters
  the construction of the cuspidal subspace through the injectivity of the
  restriction of rational characters to that split component.

## Proof

Over an infinite field, every homomorphism from a split torus to `G`
factors through the scalar torus when `A` is a division algebra
(`exists_factor_scalarTorus`,
`Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre`). Applied to `𝔾_m`
(`isSplitTorus_gm`), this writes a cocharacter as `χ = f ≫ scalarTorus b σ`.
The scalar torus is central (`scalarTorus_isCentral`), and centrality is
preserved by precomposition (`IsCentral.comp`), so `χ` is central.

A central cocharacter has full dynamic centralizer
(`isCentral_iff_dynamicCentralizer_eq_top`,
`Langlands.GroupScheme.Rational.RootAnnihilatorCentralityStatement`), and the
dynamic parabolic contains the dynamic centralizer, so `P_G(χ) = G`
(`Dynamic.parabolic_eq_top_of_centralizer`,
`Langlands.GroupScheme.Dynamic.ImproperParabolic`).

For a connected reductive group over a field, every parabolic subgroup is a
dynamic parabolic `P_G(χ)` of a cocharacter defined over the field (Milne,
*Algebraic Groups*, Theorem 25.1; in the Library `parabolicDynamic`,
`Langlands.GroupScheme.Absolute.ParabolicDynamicProof`, which proves
`ParabolicDynamicStatement`). Hence every rational parabolic subgroup functor
is the dynamic parabolic of some cocharacter
(`IsParabolicFunctor.exists_dynamicCocharacter`), and so equals `⊤`. A proper
rational parabolic would be a parabolic functor different from `⊤`, so there
is none.

For the division datum, `A` is nonzero because its dimension over `K` is
`n²` with `n > 1` (`D.dimension`, `D.rank_gt_one`), and the scheme-level
result applies to the `ℚ`-basis `D.rationalBasis` and the involution
`D.rationalInvolution` that define `D.rationalGroupScheme`.

Membership in `canonicalFullAEL2CuspidalSubmodule` is, by
`mem_canonicalFullAEL2CuspidalSubmodule`, membership in
`quotientFullAEL2CuspidalLocus`: for every proper rational parabolic `P`,
the constant term of the class along `P` converges almost everywhere and
vanishes almost everywhere. With no proper rational parabolic this condition
is vacuous, so the cuspidal subspace is the whole space.

## Origin

That a reductive group over `ℚ` which is anisotropic modulo its centre has
no proper parabolic subgroup over `ℚ` is standard (Borel–Tits). The case of
the similitude group of a division algebra with involution is used, for
example, when Clozel and Harris–Taylor treat the automorphic spectrum of such
groups as entirely cuspidal. The route above is derived for the Library: it
combines the description of split tori in the division similitude group by
the scalar torus with the dynamic description of parabolic subgroups.
