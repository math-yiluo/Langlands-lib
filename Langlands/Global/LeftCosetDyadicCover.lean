import Langlands.Global.LeftCosetConjugationCount
import Langlands.Global.SimilitudeEqualDomains

/-! # Finite covolume from dyadic multiplicities -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Langlands.Global.LeftCosetSpace

variable {H : Type*} [Group H] [TopologicalSpace H] (Γ : Subgroup H)

/-- Every orbit has at least `2^n` distinct translates in the `n`th box for
some `n`, where all boxes are left translates of one compact set. -/
def HasDyadicCover : Prop :=
  ∃ (C : Set H) (a : ℕ → H), IsCompact C ∧ ∀ x : H, ∃ n : ℕ,
    ∃ f : Fin (2^n) → Γ, Function.Injective f ∧ ∀ i, (a n)⁻¹ * ((f i : H) * x) ∈ C

theorem hasDyadicCover_of_compact {C : Set H} (hc : IsCompact C)
    (h : ∀ x : H, ∃ γ : Γ, (γ : H) * x ∈ C) : HasDyadicCover Γ := by
  refine ⟨C,fun _ => 1,hc,?_⟩
  intro x
  obtain ⟨γ,hγ⟩ := h x
  refine ⟨0,fun _ => γ,?_,fun _ => by simpa using hγ⟩
  intro i j _
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  norm_num at hi hj
  omega

variable [IsTopologicalGroup H]

/-- A covering by translates and a contracting family of subgroup elements
produce the multiplicity needed for finite volume. -/
theorem hasDyadicCover_of_conjugation (a : ℕ → H) {C K : Set H}
    (hc : IsCompact C) (hk : IsCompact K)
    (h : ∀ x : H, ∃ (n : ℕ) (γ : Γ), (a n)⁻¹ * ((γ : H) * x) ∈ C)
    (hu : ∀ n : ℕ, ∃ f : Fin (2^n) → Γ, Function.Injective f ∧
      ∀ i, (a n)⁻¹ * (f i : H) * a n ∈ K) : HasDyadicCover Γ := by
  refine ⟨K*C,a,hk.mul hc,?_⟩
  intro x
  obtain ⟨n,γ,hγ⟩ := h x
  obtain ⟨f,hf,hk'⟩ := hu n
  refine ⟨n,fun i => f i * γ, fun i j hij => hf (mul_right_cancel hij),?_⟩
  intro i
  refine ⟨_,hk' i,_,hγ,?_⟩
  simp only [Subgroup.coe_mul,mul_assoc,mul_inv_cancel_left]

variable [T2Space H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H) [μ.IsHaarMeasure]

include hΓ in
/-- The sum of reciprocal multiplicities gives a finite bound on the mass
of the Borel fundamental domain. -/
theorem HasDyadicCover.finite_mass (h : HasDyadicCover Γ) :
    HasFiniteDomainMass Γ μ (μ (fundamentalDomain Γ hΓ)) := by
  have : Countable Γ := countable_of_isDiscrete Γ hΓ
  obtain ⟨C,a,hC,h⟩ := h
  let D := fundamentalDomain Γ hΓ
  have hD := isFundamentalDomain Γ hΓ μ
  let A := fun n => (fun t => (a n)⁻¹ * t) ⁻¹' C
  have hm (n) : MeasurableSet (A n) := (measurable_const_mul _) hC.measurableSet
  have hi (n) : ∫⁻ x in D, translateCount Γ (A n) x ∂μ = μ C := by
    let k := (A n).indicator (fun _ => (1 : ℝ≥0∞))
    have hk : Measurable k := measurable_const.indicator (hm n)
    change ∫⁻ x in D, ∑' γ : Γ, k ((γ : H) * x) ∂μ = μ C
    rw [lintegral_tsum]
    · refine (hD.lintegral_eq_tsum'' k).symm.trans ?_
      refine (lintegral_indicator_one (μ := μ) (hm n)).trans ?_
      exact measure_preimage_mul μ _ C
    · exact fun γ => (hk.comp (measurable_const_mul (γ : H))).aemeasurable
  let w := fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n
  have hp (x : H) : 1 ≤ ∑' n, w n * translateCount Γ (A n) x := by
    obtain ⟨n,f,hf,he⟩ := h x
    have hl : (2 : ℝ≥0∞) ^ n ≤ translateCount Γ (A n) x := by
      let k := fun γ : Γ => (A n).indicator (fun _ => (1 : ℝ≥0∞)) ((γ : H) * x)
      have ho (i) : k (f i) = 1 := Set.indicator_of_mem (show (f i : H) * x ∈ A n from he i) _
      refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hf k)
      simp [ho, tsum_fintype]
    refine le_trans ?_ (ENNReal.le_tsum (f := fun m => w m * translateCount Γ (A m) x) n)
    refine le_trans ?_ (mul_le_mul_right hl (w n))
    unfold w
    rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow]
  refine ⟨?_,D,hD,rfl⟩
  have he : μ D ≤ (2 : ℝ≥0∞) * μ C := by
    calc
      μ D = ∫⁻ _x in D, (1 : ℝ≥0∞) ∂μ := by rw [setLIntegral_one]
      _ ≤ ∫⁻ x in D, ∑' n, w n * translateCount Γ (A n) x ∂μ := lintegral_mono hp
      _ = ∑' n, w n * μ C := by
        rw [lintegral_tsum]
        · refine tsum_congr fun n => ?_
          rw [lintegral_const_mul _ (measurable_translateCount Γ (hm n)),hi]
        · exact fun n => ((measurable_translateCount Γ (hm n)).const_mul _).aemeasurable
      _ = 2 * μ C := by rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC.measure_lt_top.ne) he

end Langlands.Global.LeftCosetSpace
