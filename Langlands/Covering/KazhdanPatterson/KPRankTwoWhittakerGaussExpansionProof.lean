import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussMeasuredExpansion

/-! # Theorem II.3.3: proof of the Gauss sum expansion of the rank-two Whittaker expression -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussExpansion
open scoped NumberField

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

/-- **Theorem II.3.3 of Kazhdan–Patterson** (*Metaplectic forms*, p. 134) at `c = 0`. -/
theorem kpRankTwoWhittakerGaussExpansion : KPRankTwoWhittakerGaussExpansionStatement.{u} := by
  intro K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor _ _ _ _ 𝔄 S h𝔄 hS𝔄 hS L hIdeal hLpow ψ hψ ε ω
    hωchar ωStar hext hB U w₀ F htest hw₀ hFtorus hFunip u hu hKub μ hμ hvolS y hy wInf hwInf χ hχ
    φ hφ σφ hσφ h32 χφ t W hW
  obtain ⟨⟨hle, hω, hωext, hω'⟩, hL⟩ := hext
  obtain ⟨hεinj, ⟨-, hεω, -⟩, -⟩ := hωchar
  obtain ⟨hFright, hF1, hSw⟩ := htest
  classical
  let P : SectionData (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) S :=
    { L := L, hB := hB, ωStar := ωStar, ε := ε, F := F, u := u, w₀ := w₀
      hε := fun a _ => (hωext ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ 0 a⟩).trans (hεω a)
      hFtorus := hFtorus
      hFright := hFright
      hu := fun v x => (projection_of_mem_localUnipotent _ U (hu v x).1).trans (by rw [(hu v x).2])
      hw₀ := fun v => if hv : v ∈ S then (hSw ⟨v, hv⟩).1 else (hw₀ v hv).2
      hFunip := fun v x g => hFunip v (u v x) g (hu v x).1
      hL := hL
      hεinj := hεinj
      hF1 := hF1
      hw₀L := fun v hv => (hw₀ v hv).1 }
  let A : ArithData _ P :=
    { ω := ω, hle := hle, hext := hωext, χ := χ, hχ := hχ, φ := φ, hφ := hφ, σφ := σφ,
      hσ := hσφ, hσ1 := by linarith }
  have hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure := fun v => (hμ v).1
  have hjac := fun γ v hv => jacquetFactor_of_mem_S hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t U h𝔄
    hS𝔄 hIdeal hLpow (fun v => (hSw v).2.2) (fun v => (hSw v).2.1)
    (fun v x hx => ((hKub v).1 x hx).1) hHaar hy γ v hv
  have hX0 : ((t 0 : K) / (t 1 : K)) ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  have hthetaLHS : kpRankTwoFiniteWhittakerCoefficient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      ⟨WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor,
        WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor⟩
      χ (fun γ => ∏ w : InfinitePlace K,
        kpRankTwoWhittakerLocalWeight _ S hB ωStar (.inr w) (y γ (.inr w)))
      (fun γ v =>
        letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
        kpRankTwoWhittakerLocalJacquetIntegral (u v)
          (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) (F (.inl v))
          (y γ (.inl v)) (w₀ v) (y t (.inl v))) =
      (HeckeEulerProduct.inverseEulerProduct χ 1)⁻¹ *
        ∑' q : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus
          (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) 0
          (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor),
          theta _ P ψ μ y t q.out := rfl
  refine ⟨fun hArg => ?_, fun hArg => ?_⟩
  · have hXS : ((t 0 : K) / (t 1 : K)) ∈ Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K :=
      fun v hv => valuation_le_one_of_argument ψ hψ h𝔄 hS𝔄 hArg hv
    refine ⟨hXS, fun T => ?_⟩
    have h := finiteWhittakerCoefficient_eq_gaussSeries_of_gaussArgument hζ hc ρ hJ s hs
      hcoeff hTor P ψ μ y t A hψ hμ h𝔄 hS𝔄 hjac hy hω hω' hS wInf hwInf W hW
      ⟨_, hXS⟩ rfl hArg T h32 χφ
    change kpGaussFiniteIntegerMass S μ = _ at hvolS
    rw [finiteGaussExpansionConstant, hvolS, Complex.ofReal_inv] at h
    exact h
  · obtain ⟨v, a, ha, z, hz, hne⟩ := exists_of_not_argument ψ hArg
    have hlev : P.u v (Multiplicative.ofAdd
        (algebraMap K (KTheory.placeCompletion K (.inl v)) ((t 0 : K) / (t 1 : K) * ((a : 𝓞 K) : K)) *
          z * rElt t v)) ∈ KPRankTwoWhittakerLevels.localLevel _ P.L v := by
      have heq : algebraMap K (KTheory.placeCompletion K (.inl v))
          ((t 0 : K) / (t 1 : K) * ((a : 𝓞 K) : K)) * z * rElt t v =
            algebraMap K (KTheory.placeCompletion K (.inl v)) ((a : 𝓞 K) : K) * z := by
        rw [rElt_eq_inv, map_mul, map_inv₀]
        have h0 : algebraMap K (KTheory.placeCompletion K (.inl v)) ((t 0 : K) / (t 1 : K)) ≠ 0 :=
          (map_ne_zero _).mpr hX0
        field_simp
      rw [heq]
      exact u_mem_localLevel hζ hc ρ hJ s hs P hIdeal (fun v x hx => ((hKub v).1 x hx).1) v ha hz
    have hzero : ∀ γ, jacquetFactor _ P ψ μ y t γ v = 0 := fun γ =>
      jacquetFactor_eq_zero_of_translate _ P ψ μ y t hHaar
        (projection_y hζ hc ρ hJ s hs hcoeff hTor y hy t (.inl v)) _ hne hlev γ
    have hθ : ∀ q : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus
        (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) 0
        (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor),
        theta _ P ψ μ y t q.out = 0 := by
      intro q
      unfold theta
      rw [(hasProd_zero_of_exists_eq_zero ⟨v, hzero q.out⟩).tprod_eq, mul_zero]
    change kpRankTwoFiniteWhittakerCoefficient _ _ χ _ _ = 0
    rw [hthetaLHS]
    simp [hθ]

end Langlands.KazhdanPatterson
