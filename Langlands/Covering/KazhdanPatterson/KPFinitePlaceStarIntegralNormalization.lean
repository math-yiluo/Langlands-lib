import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntertwiningNormalization
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalIntegral
import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsReduction

/-! # Finite-place normalized Weyl integrals in the adelic star model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter _root_.MeasureTheory NumberField IsDedekindDomain
open Langlands.GeneralLinear Langlands.Global Langlands.KTheory
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeEulerProduct
open GeneralLinear.BlockShape (singletons)
open GlobalClassFieldTheory.Reciprocity
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : Langlands.Global.FinitePlace K)

set_option hygiene false

local notation "r" => (m + 1)
local notation "V" => (Fin r → ℂ)
local notation "q" => (Sum.inl v : KTheory.NumberFieldPlace K)
set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option quotPrecheck false in
local notation "D₀" =>
  @kpNumberFieldAdelicCocycleData K _ _ n _ hζ (m + 1) c hc ρ J hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero v
local notation "hA" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "Eᵥ" => ((D₀).localCocycle q).Extension

variable [∀ b, TopologicalSpace ((D₀).localCocycle b).Extension]
  [∀ b, IsTopologicalGroup ((D₀).localCocycle b).Extension]
  (hOpen : ∀ᶠ b in cofinite, IsOpen ((D₀).liftedLevel b : Set ((D₀).localCocycle b).Extension))
  (hπ : ∀ b, IsLocalHomeomorph (projection ((D₀).localCocycle b)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension) (ε : rootsOfUnity n K →* ℂˣ)
  {H : ∀ b, Subgroup ((D₀).localCocycle b).Extension}
  (hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage p)

/-- In the adelic local cover, the regularized finite-place integral of a
smooth section of the star inducing character has an entire continuation. -/
def KPFinitePlaceStarIntegralNormalizationStatement : Prop :=
  have := ‹∀ b, IsTopologicalGroup ((D₀).localCocycle b).Extension›;
  letI : MeasurableSpace Fᵥ := borel _
  Function.Injective ε → IsKPLocalMaximalAbelianFamily D₀ H →
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    ∀ (hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H)
      (χStar : kpAdelicLocalProduct D₀ H →* ℂˣ),
      IsKPStarCharacter D₀ c σ _ hcH ω χStar →
      ∀ (χ : Fin r → Fin r → HeckeCharacter K),
        (∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
        ∀ (μ : Measure Fᵥ), μ.IsAddHaarMeasure →
          ∀ (w : Equiv.Perm (Fin r)) (a x : (D₀).RestrictedLocalCovers),
            projection ((D₀).localCocycle q) (a q) = (permutation r Fᵥ w)⁻¹ →
            ∀ φ ∈ kpLocalInducedFunctions D₀ hA q (H q)
                (kpLocalSphericalCharacter D₀ H hB χStar q),
              ∃ G : V → ℂ, Differentiable ℂ G ∧
                ∀ ν : V, (∀ ij ∈ permutationInversions r w,
                  l ij.2 + (ν ij.2).re < l ij.1 + (ν ij.1).re) →
                  let I := kpIntertwiningLocalFactor D₀ hA ν w a x q φ
                  let μ₀ := Measure.pi fun _ : permutationInversions r w⁻¹ => μ
                  Integrable I μ₀ ∧ G ν = (∏ ij ∈ permutationInversions r w,
                    (1 - coeff (χ ij.1 ij.2) v ((n : ℂ) * (ν ij.1 - ν ij.2)))) * ∫ b, I b ∂μ₀

include hcoeff hOpen hπ in
theorem kpFinitePlaceStarIntegralNormalization :
    KPFinitePlaceStarIntegralNormalizationStatement hζ c hc ρ hJ s hs v σ ε hB := by
  intro hε hH ω l hω hl hcH χStar hχStar χ hχ μ hμ w a x ha φ hφ
  let : MeasurableSpace Fᵥ := borel _
  obtain ⟨B, hBv⟩ :=
    exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v (hπ q)
  let : TopologicalSpace (Cᵥ).Extension := B.topology
  have heSymm : Continuous (eᵥ).symm := by
    have h : ((eᵥ).symm : _ → _) = (hBv.homeomorph eᵥ).symm := by
      funext y
      apply (eᵥ).injective
      rw [MulEquiv.apply_symm_apply]
      exact ((hBv.homeomorph eᵥ).apply_symm_apply y).symm
    rw [h]
    exact (hBv.homeomorph eᵥ).continuous_symm
  let P := starPrincipalSeriesCharacter (Dσ := B)
    (εσ := kpFinitePlaceCoefficientCharacter hζ v ε hε)
    hH (mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ c hc ρ hJ s hs v)
    hOpen heSymm χStar hχStar.1
    (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω hχStar)
  have hHP (b : P.subgroup) : (eᵥ).symm
      ((b : leviPreimage (singletons r) Cᵥ) : (Cᵥ).Extension) ∈ H q := b.property
  have hchar (b : P.subgroup) :
      (kpBorelHalfModulus B hnᵥ b : ℂ) * (P.character b : ℂ) =
        (kpLocalSphericalCharacter D₀ H hB χStar q ⟨_, hHP b⟩ : ℂ) := by
    rw [coe_kpLocalSphericalCharacter, mul_comm, kpBorelHalfModulus_eq_borelHalfModulus
      hζ c hc ρ hJ s hs v B b.1 (hB (localEmbedding_mem_kpAdelicLocalProduct D₀ H q (hHP b)))]
    rfl
  obtain ⟨f, hf⟩ := exists_scalarValue_eq_comp_kpFinitePlaceCoverEquiv_symm
    hζ c hc ρ hJ s hs v B hBv P hHP hchar hφ
  have hφpull : (fun y : Eᵥ => P.scalarValue hnᵥ f (eᵥ y)) = φ := by
    funext y
    rw [hf]
    exact congrArg φ ((eᵥ).symm_apply_apply y)
  have hcenter : P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω := by
    apply MonoidHom.ext
    intro t
    exact hχStar.2.1 (kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v t)
  have he (y : Eᵥ) : projection Cᵥ (eᵥ y) = projection ((D₀).localCocycle q) y :=
    kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs y
  let g := (eᵥ (a q))⁻¹
  have hg : projection Cᵥ g = permutation r Fᵥ w := by
    change projection Cᵥ ((eᵥ (a q))⁻¹) = _
    rw [map_inv, he, ha, inv_inv]
  obtain ⟨G, hGhol, hG⟩ := kpFinitePlaceIntertwiningNormalization hζ c hc ρ hcoeff hJ s hs v P
    ω l hl hcenter w g hg χ hχ μ hμ f (eᵥ (x q))
  refine ⟨G, hGhol, fun ν hν => ?_⟩
  obtain ⟨hint, hval⟩ := hG ν hν
  have hcomp := kpFinitePlaceIntertwiningIntegral_of_scalarValue
    D₀ hA v Cᵥ hnᵥ B P eᵥ he μ hμ ν w a x hg f
  let z i := kpFiniteHeightParameter v (ν i)
  let Pν := P.unramifiedTwist (kpFiniteUniformizer_isUniformizingElement v) Cᵥ B z
  let fν := P.unramifiedSectionEquiv (kpFiniteUniformizer_isUniformizingElement v) hnᵥ z f
  let F' (t : kpIntertwiningSubgroup Cᵥ B hnᵥ g) :=
    Pν.scalarValue hnᵥ fν (g⁻¹ * t.val * eᵥ (x q))
  have hint' := (integrable_kpInversionMeasure_iff hg μ F').mpr hint
  have hval' := integral_kpInversionMeasure hg μ F'
  have hlocalInt := hcomp.1.mpr hint'
  have hlocalVal := hcomp.2.trans hval'
  let R : ℂ := ∏ ij ∈ permutationInversions r w,
    (1 - coeff (χ ij.1 ij.2) v ((n : ℂ) * (ν ij.1 - ν ij.2)))
  rw [← hφpull]
  exact ⟨hlocalInt, hval.trans (congrArg (R * ·) hlocalVal.symm)⟩

end Langlands.KazhdanPatterson.WeilHilbertSymbol
