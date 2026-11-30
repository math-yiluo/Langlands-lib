import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # The relative truncation is a projection on the Levi quotient

Arthur 2005, Proposition 13.1 (p.68) and the remark after its proof (p.69), and Arthur 1980,
Lemma 1.3 (pp.91–92) and the remark after its proof (p.92), for the Levi subgroup `M_Q` of a
standard parabolic subgroup `Q`, written on `G(𝔸)` with the relative truncation `Λ^{T,Q}`
(Arthur 2005, p.73; Lapid 2011, p.312), in the form used by Lapid 2011 in the proof of Lemma 5
(p.321, "the fact that `Λ^T` is a projection"): for automorphic forms `φ`, `ψ ∈ 𝒜_Q` and
`g ∈ G(𝔸)`,

`∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{T,Q} φ(m g) · conj(Λ^{T,Q} ψ(m g)) dm
  = ∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{T,Q} φ(m g) · conj(ψ(m g)) dm`,

both integrals converging absolutely.

* `RelativeTruncationProjectionPairingStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **The relative truncation `Λ^{T,Q}` is a self-adjoint idempotent on the Levi quotient
`M_Q(F) \ M_Q(𝔸)¹` (Arthur 2005, Proposition 13.1 and p.69; Arthur 1980, Lemma 1.3,
pp.91–92), in the form of an identity of inner products of automorphic forms.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν` (with the canonical standard parabolic family `𝓕`), reflection data `D`, comparison `hρ`,
subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho` and
smooth structure `hsmooth`, there is a threshold `c₀` with the following property. For every
standard parabolic `Q` (with `Δ_0^Q = SQ`), every Haar measure `μ_M` on `M_Q(𝔸)¹`, all
automorphic forms `φ`, `ψ ∈ 𝒜_Q` (on `Q(F) U_Q(𝔸) \ G(𝔸)`, for `rho` and
`K_∞ = K ∩ G(F_∞)`), every `g ∈ G(𝔸)` and every `T ∈ 𝔞_0` with `c₀ < α(T)` for all simple
relative roots `α`, the functions `m ↦ Λ^{T,Q} φ(m g) · conj(Λ^{T,Q} ψ(m g))` and
`m ↦ Λ^{T,Q} φ(m g) · conj(ψ(m g))` are integrable on `M_Q(F) \ M_Q(𝔸)¹` for the quotient
measure of `μ_M`, and their integrals are equal. -/
def RelativeTruncationProjectionPairingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∀ (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (K : Subgroup (AdelicGroupPoints F G)),
    IsMaximalCompactSubgroup F G K →
  ∀ (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K) →
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    IsClosedSubgroup rho →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  ∃ c₀ : ℝ,
  ∀ (SQ : Finset (characterLattice T)), SQ ⊆ simpleFinset ν hG hi →
  ∀ (μM : Measure (normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))), μM.IsHaarMeasure →
  let μMQ : Measure (NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ))) :=
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))
      (isDiscrete_rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) μM
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) ψ →
  ∀ g : AdelicGroupPoints F G,
  let x : NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ)) → AdelicGroupPoints F G :=
    fun q => map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
      (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
    Integrable (fun q => relativeTruncation hG hi D hK₀ hρ SQ Tp φ (x q) *
      (starRingEnd ℂ) (relativeTruncation hG hi D hK₀ hρ SQ Tp ψ (x q))) μMQ ∧
    Integrable (fun q => relativeTruncation hG hi D hK₀ hρ SQ Tp φ (x q) *
      (starRingEnd ℂ) (ψ (x q))) μMQ ∧
    ∫ q, relativeTruncation hG hi D hK₀ hρ SQ Tp φ (x q) *
        (starRingEnd ℂ) (relativeTruncation hG hi D hK₀ hρ SQ Tp ψ (x q)) ∂μMQ =
      ∫ q, relativeTruncation hG hi D hK₀ hρ SQ Tp φ (x q) * (starRingEnd ℂ) (ψ (x q)) ∂μMQ

end Langlands.Global
