import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeightDirections

/-! # Integral levels and normalized spectral evaluations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive LiftScalar ClassicalTits ClassicalWeight
open SmoothModel ArchimedeanFactors
open scoped Classical Pointwise

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R}

namespace SmoothModel.RootSpectrum

variable (S) (δ : ℝˣ) (α : Module.Dual ℝ S.splitPart)

private theorem dual_eval_ne (ha : α ≠ 0) {H : S.splitPart} (h : S.IsTraceDual α H) :
    α H ≠ 0 := by
  have hn : (H : 𝔸) ≠ 0 := by
    intro hz
    apply ha
    ext X
    rw [← h, hz, traceForm_zero_left, LinearMap.zero_apply]
  rw [← h]
  exact (S.traceForm_self_pos_of_mem H.property hn).ne'

/-- Evaluation scale that makes each axis exactly the trace dual of `δ • α`. -/
def traceScale : ℝˣ :=
  if ha : α ≠ 0 then
    δ * Units.mk0 _ (dual_eval_ne S α ha (S.exists_isTraceDual_of_linearForm α).choose_spec)
  else 1

private theorem scaled_vector (ha : α ≠ 0) :
    S.IsTraceDual (δ.val • α) (traceVector S α (traceScale S δ α)) := by
  have h := (S.exists_isTraceDual_of_linearForm α).choose_spec
  intro X
  simp only [traceVector, traceScale, dite_eq_left ha, Units.val_mul, Units.val_mk0,
    mul_div_cancel_right₀ _ (dual_eval_ne S α ha h), Submodule.coe_smul_of_tower,
    traceForm_smul_left, h X, LinearMap.smul_apply, smul_eq_mul]

theorem graded_dual (D : Module.Dual ℝ S.splitPart → WallSpectrum)
    (ha : α ∈ S.rootDirections.roots) :
    S.IsTraceDual (δ.val • α) ((graded S (traceScale S δ) D).axis α) := by
  have hn : α ≠ 0 := by
    obtain ⟨β, hb, rfl⟩ := ha
    intro he
    have h := S.rootRay_abs hb
    simp [he] at h
  by_cases hp : 0 < α S.regularElement
  · simpa only [graded, ofPositive, ite_eq_left hp] using scaled_vector S δ α hn
  intro X
  simp only [graded, ofPositive, ite_eq_right hp, Submodule.coe_neg]
  rw [← neg_one_smul ℝ (_ : 𝔸), traceForm_smul_left,
    scaled_vector S δ (-α) (neg_ne_zero.mpr hn) X, smul_neg, LinearMap.neg_apply,
    neg_one_mul, neg_neg]

/-- The complexified trace form of a vector, with the reciprocal scale. -/
def traceTwist (Y : S.splitPart) : S.ComplexDual :=
  ParabolicPair.ComplexDual.ofReal S (δ.val⁻¹ • S.splitTraceForm Y)

theorem traceTwist_axis (D : Module.Dual ℝ S.splitPart → WallSpectrum)
    (ha : α ∈ S.rootDirections.roots) (Y : S.splitPart) :
    traceTwist S δ Y ((graded S (traceScale S δ) D).axis α) = (α Y : ℂ) := by
  change ((δ.val⁻¹ * traceForm (Y : 𝔸) ((graded S (traceScale S δ) D).axis α : 𝔸) : ℝ) : ℂ) = _
  rw [traceForm_comm, graded_dual S δ α D ha Y, LinearMap.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ δ.ne_zero]

end SmoothModel.RootSpectrum

namespace ArchimedeanClassical

variable {n : ℕ} {κ : Kind} {L : Levi κ n} {H : Lattice n → S.splitPart}

/-- The integral degree of a restricted weight relative to the regular level.
Outside the two signed positive sets the zero level may occur. -/
def levelDegree (L : Levi κ n) (β : Weight n) : ℕ+ :=
  ⟨max 1 (β L.level).natAbs, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

namespace ReadsRoots

variable (h : ReadsRoots L H) (hL : L.Standard) (e : S.regularElement = H L.level)
  {β : Weight n} (hβ : β ∈ positiveWeights L ∪ -positiveWeights L)

include hL e hβ in
theorem levelDegree_ray {y : Lattice n} (hy : y ∈ L.splitCenter) :
    ((levelDegree L β).val : ℝ) * S.rootRay (h.root β) (H y) = (β y : ℝ) := by
  obtain ⟨hg, r, hr, he⟩ := h.root_spec hL hβ
  have hn := S.isRoot_apply_regularElement_ne_zero hg
  rw [e, he L.level (level_mem hL)] at hn
  have hb : β L.level ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hd : ((levelDegree L β).val : ℝ) = |(β L.level : ℝ)| := by
    change ((max 1 (β L.level).natAbs : ℕ) : ℝ) = _
    have hp : 1 ≤ (β L.level).natAbs := Int.natAbs_pos.mpr hb
    rw [max_eq_right hp]
    simp
  rw [hd, ParabolicPair.rootRay, LinearMap.smul_apply, smul_eq_mul, e,
    he L.level (level_mem hL), he y hy, abs_mul, abs_of_pos hr]
  have hn' : |(β L.level : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hb)
  field_simp

include hL e hβ in
theorem levelDegree_axis (δ : ℝˣ) (D : Module.Dual ℝ S.splitPart → WallSpectrum)
    {y : Lattice n} (hy : y ∈ L.splitCenter) :
    ((levelDegree L β).val : ℂ) * RootSpectrum.traceTwist S δ (H y)
      ((RootSpectrum.graded S (RootSpectrum.traceScale S δ) D).axis (S.rootRay (h.root β))) =
        (β y : ℂ) := by
  have hg := (h.root_spec hL hβ).1
  rw [RootSpectrum.traceTwist_axis S δ _ D ⟨_, hg, rfl⟩]
  exact_mod_cast congrArg Complex.ofReal (h.levelDegree_ray hL e hβ hy)

end ReadsRoots
end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
