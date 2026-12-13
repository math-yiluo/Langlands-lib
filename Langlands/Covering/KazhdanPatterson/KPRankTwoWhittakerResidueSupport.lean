import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerLocalVanishing
import Mathlib.Analysis.Meromorphic.RCLike

/-! # The finite-place support bound for the analytic residue -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

/-- A meromorphic function vanishing in a right half-plane has zero
normalized residue at the origin, irrespective of its value there. -/
private theorem residue_eq_zero_of_right_half_plane {f : ℂ → ℂ} (hf : Meromorphic f)
    {b : ℝ} (hb : ∀ z, b < z.re → f z = 0) {a : ℂ}
    (ha : Tendsto (fun z : ℂ => z / 2 * f z) (𝓝[≠] 0) (𝓝 a)) : a = 0 := by
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    apply meromorphicOrderAt_eq_top_iff.mp
    apply hf.exists_meromorphicOrderAt_eq_top_iff_forall.mp
    refine ⟨((b + 1 : ℝ) : ℂ), meromorphicOrderAt_eq_top_iff.mpr ?_⟩
    have he := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show b < (((b + 1 : ℝ) : ℂ)).re by simp)
    exact (eventually_nhdsWithin_of_eventually_nhds he).mono hb
  apply tendsto_nhds_unique ha
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with z hz
  simp [hz]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K)
local notation "Torus" => kpAdelicTorusPreimage (K := K) (n := n) (r := 2)

set_option maxHeartbeats 800000 in
/-- The support assertion of Theorem II.3.1 for any analytic residue of
the given test family. -/
theorem IsKPRankTwoWhittakerAnalyticResidue.exists_support (D : Datum)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, kpNumberFieldAdelicProjection D (lift γ) = AdelicGL.rational K 2 γ})
    (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ.val)
    {𝔄 : Ideal (𝓞 K)} {S : Finset (FinitePlace K)} (h𝔄 : 𝔄 ≠ ⊥)
    (L : KPRankTwoWhittakerLevels D S)
    (hL : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
      x ∈ L.idealAt v ↔ ∃ a ∈ 𝔄, ∃ z : O (.inl v.val),
        (x : placeCompletion K (.inl v.val)) =
          algebraMap K (placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
    (hu : ∀ (v : FinitePlace K) (x : Multiplicative (placeCompletion K (.inl v))),
      u v x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) ∧
        ((projection (D.localCocycle (.inl v)) (u v x) :
          RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = Multiplicative.toAdd x)
    {w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension}
    (hK : IsKPRankTwoKubotaLevel D L u w₀)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    (F : ℂ → ∀ v : KTheory.NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
    (hF : ∀ z, IsKPRankTwoWhittakerTestFamily D U L (fun v => w₀ v.val) (F z))
    (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers) (yh : Torus D → D.RestrictedLocalCovers)
    (hyh : ∀ h, D.coverMap (yh h) = h.val)
    {W : ℂ → (Fin 2 → Kˣ) → ℂ} {ρ : Torus D → ℂ}
    (hρ : IsKPRankTwoWhittakerAnalyticResidue D σ W
      (fun z h γ v =>
        letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
        kpRankTwoWhittakerLocalJacquetIntegral (u v)
          (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) (F z (.inl v))
          (y γ (.inl v)) (w₀ v) (yh h (.inl v))) ρ) :
    ∃ c' : FinitePlace K → ℝ, (∀ v, 0 < c' v) ∧ (∀ v ∉ S, c' v = 1) ∧
      ∀ h, (∃ v, c' v < kpRankTwoFiniteRootNorm D h v) → ρ h = 0 := by
  obtain ⟨c', hc, hcS, hvan⟩ := exists_kpRankTwoWhittakerLocalJacquetIntegral_eq_zero
    D U h𝔄 L hL hψ u hu hK μ hμ
  obtain ⟨Φ, b, hmer, heq, hlim⟩ := hρ
  refine ⟨c', hc, hcS, ?_⟩
  rintro h ⟨v, hv⟩
  refine residue_eq_zero_of_right_half_plane (hmer h) (b := b) ?_ (hlim h)
  intro z hz
  rw [heq z hz h]
  refine kpRankTwoFiniteWhittakerCoefficient_eq_zero_of_eq_zero D σ _ _ _ v fun γ => ?_
  exact hvan (yh h) h (hyh h) v hv _ ((hF z).1 v) (y γ (.inl v)) (w₀ v)

/-- Combine the support bound with a scalar multiple of a function
satisfying the power-torus transformation law on finite arguments. -/
theorem hasKPRankTwoWhittakerResidueProperties_of_eq_mul (D : Datum)
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    (S : Finset (FinitePlace K)) (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (ρ : Torus D → ℂ)
    (hsupp : ∃ c' : FinitePlace K → ℝ, (∀ v, 0 < c' v) ∧ (∀ v ∉ S, c' v = 1) ∧
      ∀ h, (∃ v, c' v < kpRankTwoFiniteRootNorm D h v) → ρ h = 0)
    (C : ℂ) (W : D.cocycle.Extension → ℂ)
    (hρ : ∀ h : Torus D, AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D h.val) = 1 →
      ρ h = C * W h.val)
    (heq : ∃ c : FinitePlace K → ℝ, (∀ v, 0 < c v) ∧ (∀ v ∉ S, c v = 1) ∧
      ∀ (h₁ h₂ : Torus D),
        AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D h₁.val) = 1 →
        AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D h₂.val) = 1 →
        ∀ hd : (h₁ * h₂⁻¹).val ∈ kpPowerCenterPreimage D 0,
        (∀ v, kpRankTwoFiniteRootNorm D h₁ v ≤ c v ∧ kpRankTwoFiniteRootNorm D h₂ v ≤ c v) →
        W h₁.val = ((kpEisensteinWeylCharacter D 0 σ hσ Fin.revPerm ω ⟨_, hd⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨_, kpPowerCenterPreimage_le_borelPreimage D 0 hd⟩ : ℂ)) * W h₂.val) :
    HasKPRankTwoWhittakerResidueProperties D σ hσ S ω ρ := by
  obtain ⟨c', hc', hc'S, hvan⟩ := hsupp
  obtain ⟨c, hc, hcS, hW⟩ := heq
  refine ⟨c, c', fun v => ⟨hc v, hc' v⟩, fun v hv => ⟨hcS v hv, hc'S v hv⟩, hvan, ?_⟩
  intro h₁ h₂ h₁f h₂f hd hsmall
  let d : kpPowerCenterPreimage D 0 := ⟨_, hd⟩
  let a := kpEisensteinWeylCharacter D 0 σ hσ Fin.revPerm ω d
  let b := borelHalfModulus (kpNumberFieldAdelicProjection D)
    ⟨_, kpPowerCenterPreimage_le_borelPreimage D 0 hd⟩
  change ((a : ℂ) * (b : ℂ))⁻¹ * ρ h₁ = ρ h₂
  rw [hρ h₁ h₁f, hρ h₂ h₂f, hW h₁ h₂ h₁f h₂f hd hsmall, mul_left_comm C,
    inv_mul_cancel_left₀ (mul_ne_zero a.ne_zero b.ne_zero)]

end Langlands.KazhdanPatterson
