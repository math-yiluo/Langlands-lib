import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegral

/-! # Compact averages for opposite intertwining integrals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean MeasureTheory Function
open scoped ComplexConjugate _root_.InnerProductSpace

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {E : Type b} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F D : G → E}

/-- The compact average of a mixed coefficient at a right translate. -/
def average (R : RealReductiveGroup 𝔸 G) (F D : G → E) (g : G) : ℂ :=
  ∫ k : R.maximalCompact, ⟪F (k.val * g⁻¹), D (k.val * g⁻¹)⟫_ℂ ∂R.maximalCompactHaar

theorem continuous_average (R : RealReductiveGroup 𝔸 G) (hF : Continuous F) (hD : Continuous D) :
    Continuous (average R F D) := by
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let f := fun g : G => fun k : R.maximalCompact => ⟪F (k.val * g⁻¹), D (k.val * g⁻¹)⟫_ℂ
  have hc : Continuous (uncurry f) := by unfold f uncurry; fun_prop
  have h := continuous_parametric_integral_of_continuous
    (μ := R.maximalCompactHaar) hc isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

theorem average_mul_compact (hF : Continuous F) (hD : Continuous D)
    (g : G) (k : R.maximalCompact) : average R F D (g * k.val) = average R F D g := by
  let f := fun t : R.maximalCompact => ⟪F (t.val * g⁻¹), D (t.val * g⁻¹)⟫_ℂ
  have hc : Continuous f := by unfold f; fun_prop
  have hp := R.measurePreserving_mul_right_maximalCompactHaar k⁻¹
  change _ = ∫ t, f t ∂R.maximalCompactHaar
  refine Eq.trans ?_ ((integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
    (congrArg (fun m => ∫ t, f t ∂m) hp.map_eq))
  apply integral_congr_ae
  filter_upwards with t
  simp only [f, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]

theorem average_mul_left {g h : G} (he : ∀ t, ⟪F (t * h⁻¹), D (t * h⁻¹)⟫_ℂ = ⟪F t, D t⟫_ℂ) :
    average R F D (h * g) = average R F D g := by
  apply integral_congr_ae
  filter_upwards with k
  rw [mul_inv_rev, ← mul_assoc, he]

theorem conj_average (R : RealReductiveGroup 𝔸 G) (F D : G → E) (g : G) :
    conj (average R F D g) = average R D F g := by
  simp only [average, ← integral_conj, inner_conj_symm]

variable {X : Type c} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {s : X → G} {J : G → E}

/-- A compact restriction given by an integral with a bound uniform in the compact variable. -/
def RadicalIntegral (R : RealReductiveGroup 𝔸 G) (μ : Measure X) (s : X → G)
    (F J : G → E) : Prop :=
  (∀ k : R.maximalCompact, Integrable (fun x => F (k.val * (s x)⁻¹)) μ ∧
    J k.val = ∫ x, F (k.val * (s x)⁻¹) ∂μ) ∧
  ∃ b : X → ℝ, Integrable b μ ∧ ∀ k : R.maximalCompact, ∀ x, ‖F (k.val * (s x)⁻¹)‖ ≤ b x

variable [CompleteSpace E] [SFinite μ] [SecondCountableTopology X]

theorem RadicalIntegral.pair_right (h : RadicalIntegral R μ s F J) (hs : Continuous s)
    (hF : Continuous F) (hD : Continuous D) (hd : ∀ g x, D (g * (s x)⁻¹) = D g) :
    (∫ k : R.maximalCompact, ⟪D k.val, J k.val⟫_ℂ ∂R.maximalCompactHaar) =
      ∫ x, average R D F (s x) ∂μ := by
  let := R.secondCountableTopology
  have : SecondCountableTopology R.maximalCompact :=
    TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
  obtain ⟨b, hb, hle⟩ := h.2
  let f := fun k : R.maximalCompact => fun x => ⟪D k.val, F (k.val * (s x)⁻¹)⟫_ℂ
  have hc : Continuous (uncurry f) := by unfold f uncurry; fun_prop
  have ht : Integrable (fun k : R.maximalCompact => ‖D k.val‖) R.maximalCompactHaar :=
    (hD.comp continuous_subtype_val).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (uncurry f) (R.maximalCompactHaar.prod μ) := by
    apply (ht.mul_prod hb).mono' hc.aestronglyMeasurable
    filter_upwards with p
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hle p.1 p.2) (norm_nonneg _))
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with k
    rw [(h.1 k).2, ← integral_inner (h.1 k).1]
  · apply integral_congr_ae
    filter_upwards with x
    simp only [average, hd, f]

theorem RadicalIntegral.pair_left (h : RadicalIntegral R μ s F J) (hs : Continuous s)
    (hF : Continuous F) (hD : Continuous D) (hd : ∀ g x, D (g * (s x)⁻¹) = D g) :
    (∫ k : R.maximalCompact, ⟪J k.val, D k.val⟫_ℂ ∂R.maximalCompactHaar) =
      ∫ x, average R F D (s x) ∂μ := by
  simpa only [← integral_conj, inner_conj_symm, conj_average] using
    congrArg (conj : ℂ → ℂ) (h.pair_right hs hF hD hd)

variable {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}

theorem norm_kernel_compact (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν)
    (k : R.maximalCompact) (z : w.domain) :
    ‖w.kernel F k.val z‖ ≤ w.weight ν z * ‖P.normalizedInductionCompactRestriction σ ν F‖ := by
  rw [← w.kernel_translate]
  refine (w.norm_kernel_le hσ _ z).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖F.val ((k.val⁻¹)⁻¹ * t.val)‖ ≤ _
  rw [inv_inv]
  exact (P.normalizedInductionCompactRestriction σ ν F).norm_coe_le_norm (k * t)

/-- Pull the integral in a same-Levi operator back by any representatives that
give the prescribed quotient measure. -/
theorem radicalIntegral_of_realizes {Y : Type c} [MeasurableSpace Y] {η : Measure Y}
    [MeasurableSpace w.domain] {ξ : Measure w.domain} (hw : w.rep = 1)
    (hσ : σ.IsUnitary) (hi : Integrable (w.weight ν) ξ)
    {A : w.Operator σ ν} (hA : w.Realizes ξ A) (t : Y → radical Q)
    (ht : MeasurePreserving (fun y => (Quotient.mk _ (t y) : w.domain)) η ξ)
    (F : P.normalizedInductionSmooth σ ν) :
    RadicalIntegral R η (fun y => (t y : G)) F.val (A F).val := by
  let q := fun y => (Quotient.mk _ (t y) : w.domain)
  have he (k : R.maximalCompact) :
      (fun y => F.val (k.val * (t y : G)⁻¹)) = w.kernel F k.val ∘ q := by
    funext y
    rw [comp_apply, show q y = Quotient.mk _ (t y) from rfl, w.kernel_mk, hw, mul_one]
  constructor
  · intro k
    obtain ⟨hi', ha⟩ := hA F k.val
    rw [he, ← ha]
    refine ⟨ht.integrable_comp_of_integrable hi', ?_⟩
    have hm := hi'.aestronglyMeasurable
    rw [← ht.map_eq] at hm
    exact (congrArg (fun m => ∫ z, w.kernel F k.val z ∂m) ht.map_eq.symm).trans
      (integral_map ht.measurable.aemeasurable hm)
  · refine ⟨fun y => w.weight ν (q y) * ‖P.normalizedInductionCompactRestriction σ ν F‖,
      (ht.integrable_comp_of_integrable hi).mul_const _, ?_⟩
    intro k y
    rw [show F.val (k.val * (t y : G)⁻¹) = w.kernel F k.val (q y) from congrFun (he k) y]
    exact norm_kernel_compact hσ F k (q y)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
