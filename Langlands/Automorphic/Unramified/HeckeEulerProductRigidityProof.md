# Proof: Euler-product rigidity for finite families of Hecke characters

The module `Langlands.Automorphic.Unramified.HeckeEulerProductRigidityProof`
proves the theorem

- `Langlands.Automorphic.Unramified.heckeEulerProductRigidity :
  HeckeEulerProductRigidityStatement.{u}`

for an arbitrary universe `u`, with no hypothesis. The statement is in
`Langlands.Automorphic.Unramified.HeckeCharacterRigidityStatement`: two
finite families `χ : Fin r → HeckeCharacter K` and `η : Fin s → HeckeCharacter K`
of Hecke characters of a number field `K`, unramified outside a finite set `S`
of finite places, such that

`∏ i, (1 - C (χ_i,v(π)) * X) = ∏ j, (1 - C (η_j,v(π)) * X)`

for every finite place `v ∉ S` and every `π : (K_v)ˣ` of valuation
`exp (-1)`, satisfy `χ i = η (e i)` for some bijection `e : Fin r ≃ Fin s`.
Lengths and multiplicities are part of the conclusion.

Of the hypotheses, the proof uses the Euler identity only at one uniformizer
per place, the canonical one. It does not use the two unramifiedness
hypotheses: finite ramification of each single character comes from the
Library theorem `HeckeFunctionalEquation.exists_finset_isUnramifiedAt`
(module `Langlands.Global.Factors.HeckeFiniteRamification`). Only this
conjunct of `HeckeCharacterRigidityStatement` is proved here.

The module also proves three lemmas on the automorphic `GL(1)` realization
`RankOneHecke.cuspidal χ` of a Hecke character (module
`Langlands.Automorphic.RankOneHeckeRealization`) and its mixed-rank class
`RankOneHecke.cuspidalClass χ` (module
`Langlands.Automorphic.Unramified.IsobaricHeckeRankOneRecovery`). They hold
over every number field `F` with `[CompactSpace (AdeleQuotient F)]`.

## Mathematical origin

The theorem is the rank-one case of the multiplicity recovery in
Jacquet–Shalika, *On Euler Products and the Classification of Automorphic
Forms II* (Amer. J. Math. 103 (1981)), Theorem 4.4, printed p. 809
(literature ID `jacquet-shalika-1981-euler-ii`): equality of almost all
unramified Euler factors of two isobaric sums recovers the cuspidal
constituents with multiplicities. For `GL(1)` the cuspidal constituents are
Hecke characters. That an unramified local quasi-character is determined by
its value at a uniformizer is in Weil, *Basic Number Theory* (2nd ed.,
1973), Chapter VII, §§3–4 (literature ID `weil-1973-basic-number-theory`).
The page of `HeckeCharacterRigidityStatement` records the exact passages of
both sources. The proof below applies the Library's mixed-rank recovery
theorem rather than repeating the analytic argument of Jacquet–Shalika.

## Lemmas (namespace `Langlands.Automorphic.RankOneHecke`)

- `eventually_finiteUniformizerValue_eq_of_isoClass_eq`: if
  `(cuspidal χ).isoClass = (cuspidal η).isoClass`, then
  `χ.finiteUniformizerValue v = η.finiteUniformizerValue v` for all finite
  places `v` outside a finite set (`Filter.cofinite`).

  *Proof.* The twisted constant presentation `presentation η` attaches its
  spectral system to the class of `cuspidal η`, which is the class of
  `cuspidal χ`. By `CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff`
  (module `Langlands.Automorphic.CuspidalSpectralPresentation`) there is a
  presentation `P` of `cuspidal χ` itself whose spectral system is that of
  `presentation η`. Two presentations of one realization have the same Euler
  polynomials wherever both are defined
  (`CuspidalSpectralPresentation.spectralSystem_sameEulerPolynomials`, module
  `Langlands.Automorphic.AssociatedPresentationSpectrum`), applied to
  `presentation χ` and `P`. Outside the exceptional sets of `presentation χ`
  and `presentation η`, `RankOneHecke.presentation_eulerPolynomial` computes
  both polynomials as `1 - C (χ_v(ϖ_v)) * X` and `1 - C (η_v(ϖ_v)) * X`.
  Comparing coefficients of `X` gives the equality of the uniformizer values.
  The presentations are taken in the universe `0`.

- `isoClass_cuspidal_injective`: the map `χ ↦ (cuspidal χ).isoClass` is
  injective.

  *Proof.* Let `Sχ` and `Sη` be finite sets outside which `χ` and `η` are
  unramified (`HeckeFunctionalEquation.exists_finset_isUnramifiedAt`), and
  let `T` be the finite set of places where the previous lemma fails. At a
  finite place `v` outside `T ∪ Sχ ∪ Sη`, both local components are trivial
  on the local integral units and agree at the canonical uniformizer `ϖ_v` of
  `CompletionPadic.padicField v`, which has valuation `exp (-1)`
  (`CompletionPadic.valued_uniformizerUnit_padicFieldAt`). Hence they agree at
  `ϖ_v⁻¹`, of valuation `exp 1`, and
  `HeckeCharacter.finiteComponent_ext_of_generator` (module
  `Langlands.Global.HeckeNormTwist`) gives
  `χ.finiteComponent v = η.finiteComponent v`. The published
  `heckeLocalComponentRigidity` (module
  `Langlands.Automorphic.Unramified.HeckeLocalComponentRigidityProof`),
  applied with the finite set `T ∪ Sχ ∪ Sη`, gives `χ = η`.

- `cuspidalClass_injective`: the map `cuspidalClass` from Hecke characters
  to mixed-rank cuspidal classes is injective. Both classes have rank index
  `0`, so `PositiveRankCuspidalClass.ofFixedRank_injective 0` reduces this to
  the previous lemma.

## Proof of `heckeEulerProductRigidity`

Fix `K`, the two families and `S`. The adele quotient of `K` is compact by
`compactSpace_adeleQuotient` (module `Langlands.Global.AdeleQuotientCompactProof`).

1. **Euler polynomials.** Let `cuspidalSystem.{u, 0} (χ i)` and
   `cuspidalSystem.{u, 0} (η j)` be the spectral systems of the rank-one
   presentations. At a finite place `v ∉ S` outside the exceptional sets, the
   Euler polynomial of the finite sum of a family of systems is the product of
   their Euler polynomials (`SpectralSystem.finiteSum_eulerPolynomial`), and
   each factor is `1 - C (χ_i,v(ϖ_v)) * X` for the canonical uniformizer
   `ϖ_v` (`RankOneHecke.cuspidalSystem_eulerPolynomial`). Since `ϖ_v` has
   valuation `exp (-1)`, the hypothesis of the statement at `v` and `ϖ_v`
   identifies the two products. So the finite sums of the two families of
   systems satisfy `SameEulerPolynomials`.
2. **Constituent recovery.** The systems are attached to the classes
   `cuspidalClass (χ i)` and `cuspidalClass (η j)`
   (`RankOneHecke.cuspidalClass_hasSpectralSystem`). The third conjunct of
   `cuspidalSpectralRigidity.{u, 0}` (module
   `Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof`), which is
   `CuspidalEulerConstituentRecoveryStatement`, gives `e : Fin r ≃ Fin s` with
   `cuspidalClass (χ i) = cuspidalClass (η (e i))` for every `i`.
3. **Characters.** `cuspidalClass_injective` turns each equality of classes
   into `χ i = η (e i)`.

The theorem depends on the axioms `propext`, `Classical.choice` and
`Quot.sound` only.
