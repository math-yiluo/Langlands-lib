import Langlands.Global.AdelicRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # The inner product of truncated forms as an alternating sum of regularized integrals

Lapid 2011, Lemma 5 (1) (p.321): for automorphic forms `φ`, `ψ` on `G(F) \ G(𝔸)`,
`∑_{P ⊇ P_0} (−1)^{dim 𝔞_P^G} I_P(φ_P, ψ_P, τ̂_P, T, ω) = ∫_{G(F) \ G(𝔸)¹} Λ^T φ · conj(Λ^T ψ)`,
an equality of meromorphic functions of `ω`; in particular the left-hand side does not depend on
`ω`. The proposition `RegularizedTruncatedInnerProductAlternatingSumStatement` states it at every
point `ω` where all the regularized integrals `I_P` are defined (`regularizedTruncatedInnerProduct`),
for `T` beyond a threshold that depends neither on the forms nor on `ω`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, Lemma 5 (1) (p.321): the inner product of truncated automorphic forms is the
alternating sum of Lapid's regularized integrals of their constant terms.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν` (with the canonical standard parabolic family `𝓕`), reflection data `D`, comparison `hρ`,
subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho`,
smooth structure `hsmooth` and Haar measure `μ₁` on `G(𝔸)¹`, there is a threshold `c₀` with the
following property. For all automorphic forms `φ`, `ψ` on `G(F) \ G(𝔸)` (for `rho` and
`K_∞ = K ∩ G(F_∞)`), every `T ∈ 𝔞_0` with `c₀ < α(T)` for all simple relative roots `α`, and
every `ω ∈ 𝔞_{0,ℂ}^*` at which, for every standard parabolic `P` (with `Δ_0^P = SP`), the
meromorphic continuation of `I_P(φ_P, ψ_P, τ̂_P, T, ·)` has a value
(`HasRegularizedTruncatedInnerProduct`, for the constant terms `φ_P`, `ψ_P`),
`∑_P (−1)^{|Δ_0| − |Δ_0^P|} I_P(φ_P, ψ_P, τ̂_P, T, ω) = ∫_{G(F) \ G(𝔸)¹} Λ^T φ · conj(Λ^T ψ)`,
the integral for the quotient measure of `μ₁` on `G(F) \ G(𝔸)¹`. -/
def RegularizedTruncatedInnerProductAlternatingSumStatement : Prop :=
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
  ∀ (μ₁ : Measure (normOneSubgroup F G)), μ₁.IsHaarMeasure →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let μQ : Measure (NormOneRationalQuotient F G) :=
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) μ₁
  ∃ c₀ : ℝ,
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top ψ →
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
  ∀ ω₀ : V T →ₗ[ℝ] ℂ,
    (∀ SP ∈ (simpleFinset ν hG hi).powerset, ∃ v,
      HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp
        (𝓕.constantTerm (𝓕.finsetIndex SP) φ) (𝓕.constantTerm (𝓕.finsetIndex SP) ψ) ω₀ v) →
    ∑ SP ∈ (simpleFinset ν hG hi).powerset,
        (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
          regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp
            (𝓕.constantTerm (𝓕.finsetIndex SP) φ) (𝓕.constantTerm (𝓕.finsetIndex SP) ψ) ω₀ =
      ∫ q, normOneTruncation hG hi D hK₀ hρ Tp (fun x => φ x) q.out *
          (starRingEnd ℂ) (normOneTruncation hG hi D hK₀ hρ Tp (fun x => ψ x) q.out) ∂μQ

end Langlands.Global
