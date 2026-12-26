import Langlands.Endoscopy.SimultaneousTransfer.OrbitLabels

/-! # Interpolation for a subset of the relative characters -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances

universe u w v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

private theorem characterSum {G I : Type*} [CommGroup G] [Fintype I]
    (e : I ≃ G) (χ ψ : G →* ℂˣ) [Decidable (χ = ψ)] :
    ∑ i, (χ (e i) : ℂ) * (ψ (e i) : ℂ)⁻¹ = if χ = ψ then (Fintype.card I : ℂ) else 0 := by
  split
  · next he =>
    subst ψ
    simp
  · next h =>
    obtain ⟨t, ht⟩ : ∃ t, χ t ≠ ψ t := by
      by_contra! he
      exact h (MonoidHom.ext he)
    let σ := (e.trans (Equiv.mulLeft t)).trans e.symm
    let a := (χ t : ℂ) * (ψ t : ℂ)⁻¹
    have ha : a ≠ 1 := fun he => ht (Units.ext
      ((mul_inv_eq_one₀ (Units.ne_zero (ψ t))).mp he))
    let g := fun i => (χ (e i) : ℂ) * (ψ (e i) : ℂ)⁻¹
    have translate (i) : g (σ i) = a * g i := by
      have step : e (σ i) = t * e i := e.apply_symm_apply _
      simp only [g, step, map_mul, Units.val_mul, mul_inv, a]
      ac_rfl
    have hs := Equiv.sum_comp σ g
    simp only [translate, ← Finset.mul_sum] at hs
    exact (mul_eq_zero.mp (show (a - 1) * ∑ i, g i = 0 by
      rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr ha)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {p : Regular Z.X.α}

local notation "m" => Z.X.D.model p

namespace RowAt
variable (b : Z.RowAt p)
local notation "R" => Z.representatives b.index

/-- Identify the actual representatives in the matching sum with rational classes. -/
def column : ↥(R).reps ≃ ↥(Z.rationalClasses p) :=
  ((R).classEquiv (m) b.mem).trans (Z.toClasses p)

/-- The row scalar includes the determinant factor and the value at the anchor. -/
def scale : ℂ := (Z.main b.index.1).N.twistRoot * Z.factor b.index p

/-- The column scalar includes the inverse index for the neutral convention. -/
def weight (i : ↥(R).reps) : ℂ :=
  b.relativeFactor i.val * (Z.X.D.index i.val : ℂ)⁻¹

omit [CharZero F] in
theorem scale_ne : b.scale ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    ((LocalField.residueNormalizedAbsoluteValue F).pos (Z.main b.index.1).N.nonzero)).ne') ?_
  unfold factor NormData.extend
  rw [dite_eq_left b.mem]
  exact Units.ne_zero _

omit [CharZero F] in
theorem weight_ne (i : ↥(R).reps) : b.weight i ≠ 0 := by
  apply mul_ne_zero (b.relativeFactor_ne_zero ((R).classes.mem i))
  apply inv_ne_zero
  have hp : 0 < Z.X.D.index i.val := by
    let Q := LeftQuotient ((neutralPoints (Z.X.D.model i.val).i).subgroupOf
      ((rationalTwist Z.X.α).centralizer i.val.val))
    have : Finite Q := (Z.X.D.components i.val).finite
    have : Nonempty Q := ⟨leftQuotientMap _ 1⟩
    exact Nat.card_pos
  exact_mod_cast hp.ne'

variable {b} {r : Z.RowAt p}

theorem RelativeLabel.coefficient {ξ : ↥(Z.rationalClasses p) →* ℂˣ}
    (h : r.RelativeLabel b ξ) (i : ↥(R).reps) :
    (Z.main r.index.1).N.twistRoot * Z.factor r.index i.val * (Z.X.D.index i.val : ℂ)⁻¹ =
      r.scale * (ξ (b.column i) : ℂ) * b.weight i := by
  have hi := (R).classes.mem i
  have hr := (r.classRatio_apply b hi ((R).classEquiv_spec (m) b.mem i)).symm.trans (h _)
  have hd : r.relativeFactor i.val = (ξ (b.column i) : ℂ) * b.relativeFactor i.val :=
    (div_eq_iff (b.relativeFactor_ne_zero hi)).mp (congrArg Units.val hr)
  have hn := (mul_ne_zero_iff.mp r.scale_ne).2
  have he : Z.factor r.index i.val = (ξ (b.column i) : ℂ) * b.relativeFactor i.val *
      Z.factor r.index p := (div_eq_iff hn).mp (by rw [div_eq_mul_inv]; exact hd)
  rw [he]
  unfold scale weight
  ac_rfl

theorem RelativeLabel.sum {χ : ↥(Z.rationalClasses p) →* ℂˣ}
    (h : r.RelativeLabel b χ) (f : Z.X.tests.Test) :
    (Z.main r.index.1).rows.row r.index.2 f =
      r.scale * ∑ i : ↥(R).reps, (χ (b.column i) : ℂ) *
        (b.weight i * Z.X.tests.orbital i.val f) := by
  let o := fun i : Regular Z.X.α => Z.X.tests.orbital i
  change Finsupp.linearCombination ℂ o ((Z.main r.index.1).A.coeff r.index.2.val
    (Z.representatives r.index)) f = _
  have same : (Z.representatives r.index).reps = (R).reps :=
    NormData.consistent_eq _ _ (r.same b)
  simp only [Factors.coeff, map_sum, LinearMap.sum_apply, Finsupp.linearCombination_single,
    LinearMap.smul_apply, smul_eq_mul]
  rw [same, ← Finset.sum_attach, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Z.main r.index.1).N.twistRoot * Z.factor r.index i.val * (Z.X.D.index i.val : ℂ)⁻¹ *
    Z.X.tests.orbital i.val f = _
  rw [h.coefficient, mul_assoc, mul_assoc]

variable (b)

/-- Prescribe arbitrary values on any family of distinctly labeled rows. -/
theorem interpolate {J : Type v} [Finite J] (rows : J → Z.RowAt p)
    (labels : J → ↥(Z.rationalClasses p) →* ℂˣ) (inj : Function.Injective labels)
    (rel : ∀ j, (rows j).RelativeLabel b (labels j))
    (U : Set (rationalPoints Z.X.G)) (ho : IsOpen U)
    (hu : ∀ i : ↥(R).reps, i.val.val ∈ U) (v : J → ℂ) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∧
      ∀ j, (Z.main (rows j).index.1).rows.row (rows j).index.2 f = v j := by
  classical
  let := Fintype.ofFinite J
  let n := (Fintype.card ↥(R).reps : ℂ)
  have hn : n ≠ 0 := by
    have : Nonempty ↥(R).reps := ⟨b.column.symm 1⟩
    unfold n
    exact_mod_cast (Fintype.card_pos (α := ↥(R).reps)).ne'
  let t := fun j => (v j / (rows j).scale) / n
  let x := fun i : ↥(R).reps => (∑ j, (labels j (b.column i) : ℂ)⁻¹ * t j) / b.weight i
  let A := Z.main b.index.1
  have kernel := (matchingSum orbitalCharacter centralizerIndex _ _ _ _ _ _ _ _ _ _ A.A
    A.measures Z.X.d (Z.Y (Z.top b.index.1)).s A.reps b.index.2 0).1
  obtain ⟨f, hf, val⟩ := orbitalInterpolation Z.X.D Z.X.d (R).reps (R).classes.separates
    (fun i => semisimpleOrbitProper _ Z.X.D.reductive _ Z.X.D.finiteOrder _
      (Z.X.D.model i.val).toSemisimpleModel (Z.X.D.le i.val))
    (fun i => kernel _ ((R).classes.mem i)) (fun i => Z.X.D.discriminant_ne_zero i.val)
    U ho hu x
  refine ⟨f, hf, fun j => ?_⟩
  rw [(rel j).sum]
  have norm (i : ↥(R).reps) : b.weight i * Z.X.tests.orbital i.val f =
      ∑ k, (labels k (b.column i) : ℂ)⁻¹ * t k := by
    have h : Z.X.tests.orbital i.val f = x i := val i
    rw [h]
    exact mul_div_cancel₀ _ (b.weight_ne i)
  simp only [norm]
  have he : ∑ i : ↥(R).reps, (labels j (b.column i) : ℂ) *
      (∑ k, (labels k (b.column i) : ℂ)⁻¹ * t k) = n * t j := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, characterSum, inj.eq_iff, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  rw [he]
  change (rows j).scale * (n * ((v j / (rows j).scale) / n)) = v j
  rw [mul_div_cancel₀ _ hn, mul_div_cancel₀ _ (rows j).scale_ne]

end RowAt
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
