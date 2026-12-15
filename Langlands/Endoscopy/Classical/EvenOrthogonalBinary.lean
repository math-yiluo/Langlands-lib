import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # The split binary special orthogonal group

We recover the rational matrix from its first column and evaluate that column
in the two split coordinates. The reflection interchanges the evaluations.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal

open scoped _root_.Matrix

universe u
variable {F : Type u} [Field F] {d : Fˣ} {r : F}

local notation "L" => (Sum.inl none : Index 0)
local notation "R" => (Sum.inr none : Index 0)

private theorem binary_cases (i : Index 0) : i = L ∨ i = R := by
  rcases i with (_ | i) | (_ | i) <;> simp <;> exact Fin.elim0 i

private theorem binary_det (A : Matrix (Index 0) (Index 0) F) :
    A.det = A L L * A R R - A L R * A R L := by
  let e : Fin 2 ≃ Index 0 :=
    { toFun := ![L, R]
      invFun := Sum.elim (fun _ => 0) (fun _ => 1)
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; rcases binary_cases i with rfl | rfl <;> rfl }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

private theorem binary_sum (f : Index 0 → F) : ∑ i, f i = f L + f R := by
  have hu : (Finset.univ : Finset (Index 0)) = {L, R} := by
    ext i
    rcases binary_cases i with rfl | rfl <;> simp
  rw [hu]
  simp

private theorem binary_mem (g : full 0 d) : g ∈ special 0 d ↔ (matrix g).det = 1 := by
  change LinearEquiv.det g.val = 1 ↔ (LinearMap.toMatrix' g.val.toLinearMap).det = 1
  rw [← Units.val_inj, LinearEquiv.coe_det, LinearMap.det_toMatrix']
  rfl

private theorem binary_columns [CharZero F] (g : special 0 d) :
    let A := matrix g.val
    A L L ^ 2 - d.val * A R L ^ 2 = 1 ∧ A L R = d.val * A R L ∧ A R R = A L L := by
  let A := matrix g.val
  have hdet := (binary_mem g.val).mp g.property
  rw [binary_det] at hdet
  have h (v w : Space 0 F) : pairing 0 d (g.val.val v) (g.val.val w) = pairing 0 d v w :=
    g.val.property v w
  have h₁ := h (Pi.single L 1) (Pi.single L 1)
  have h₂ := h (Pi.single L 1) (Pi.single R 1)
  simp [pairing] at h₁ h₂
  have hn : A L L ^ 2 - d.val * A R L ^ 2 = 1 := by
    rw [sq, sq, ← mul_assoc]
    exact h₁
  have ho : A L L * A L R - d.val * A R L * A R R = 0 := h₂
  refine ⟨hn, ?_, ?_⟩
  · change A L R = d.val * A R L
    change A L L * A R R - A L R * A R L = 1 at hdet
    linear_combination A L L * ho + d.val * A R L * hdet - A L R * hn
  · change A R R = A L L
    change A L L * A R R - A L R * A R L = 1 at hdet
    linear_combination A L L * hdet + A R L * ho - A R R * hn

private theorem binary_realize (a c : F) (hn : a ^ 2 - d.val * c ^ 2 = 1) :
    ∃ g : special 0 d, matrix g.val L L = a ∧ matrix g.val R L = c := by
  let A : Matrix (Index 0) (Index 0) F := Matrix.of fun i =>
    Sum.elim (fun _ => Sum.elim (fun _ => a) (fun _ => d.val * c))
      (fun _ => Sum.elim (fun _ => c) (fun _ => a)) i
  have hdet : A.det = 1 := by
    rw [binary_det]
    change a * a - d.val * c * c = 1
    simpa only [sq, mul_assoc] using hn
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (hdet.symm ▸ isUnit_one)
  let f := A.toLinearEquiv' hunit.invertible
  have hf : f ∈ full 0 d := by
    intro v w
    change pairing 0 d (A *ᵥ v) (A *ᵥ w) = pairing 0 d v w
    simp only [pairing, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Matrix.mulVec,
      dotProduct, binary_sum, A, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    linear_combination 2 * (v L * w L - d.val * v R * w R) * hn
  let g : full 0 d := ⟨f, hf⟩
  have hg : matrix g = A := LinearMap.toMatrix'_toLin' A
  refine ⟨⟨g, (binary_mem g).mpr (hg.symm ▸ hdet)⟩, ?_⟩
  change matrix g L L = a ∧ matrix g R L = c
  rw [hg]
  exact ⟨rfl, rfl⟩

private theorem binary_mul (g h : special 0 d) :
    matrix (g * h).val = matrix g.val * matrix h.val :=
  LinearMap.toMatrix'_comp g.val.val.toLinearMap h.val.val.toLinearMap

private theorem binary_act (g : special 0 d) :
    let A := matrix (action 0 d (-1) g).val
    A L L = matrix g.val L L ∧ A R L = -matrix g.val R L := by
  have hc : component 0 d (-1) = epsilon 0 d := by simp [component]
  have he : (epsilon 0 d)⁻¹ = epsilon 0 d := by
    apply Subtype.ext
    exact LinearEquiv.ext fun v => rfl
  have h : (action 0 d (-1) g).val = epsilon 0 d * g.val * epsilon 0 d := by
    change component 0 d (-1) * g.val * (component 0 d (-1))⁻¹ = _
    rw [hc, he]
  dsimp only
  rw [h]
  have hv : reflect 0 F (Pi.single L 1) = Pi.single L 1 := by
    funext i
    rcases binary_cases i with rfl | rfl <;> simp [reflect]
  change (reflect 0 F (g.val.val (reflect 0 F (Pi.single L 1)))) L = _ ∧
    (reflect 0 F (g.val.val (reflect 0 F (Pi.single L 1)))) R = _
  rw [hv]
  exact ⟨rfl, rfl⟩

private theorem binary_split [CharZero F] (hr : r ^ 2 = d.val) (g : special 0 d) (t : Fˣ)
    (ht : t.val = matrix g.val L L + r * matrix g.val R L)
    (hi : (t⁻¹).val = matrix g.val L L - r * matrix g.val R L) :
    sourceMatrix r g.val = binaryDiagonal t := by
  have hr0 : r ≠ 0 := by intro h; apply d.ne_zero; rw [← hr, h]; simp
  have hu : IsUnit (changeBasis 0 r).det := by
    rw [binary_det]
    change IsUnit (1 * -r - r * 1)
    rw [show 1 * -r - r * 1 = -2 * r by ring]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hr0)
  obtain ⟨_, hb, he⟩ := binary_columns g
  have h : changeBasis 0 r * matrix g.val = binaryDiagonal t * changeBasis 0 r := by
    ext i j
    rw [Matrix.mul_apply, binary_sum, binaryDiagonal, Matrix.diagonal_mul]
    rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
      simp only [changeBasis, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ite_true,
        hb, he, ht, hi, ← hr] <;> ring
  change changeBasis 0 r * (matrix g.val).map id * (changeBasis 0 r)⁻¹ = _
  rw [Matrix.map_id, h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- Split coordinates realize the binary special orthogonal group as the units,
with the nontrivial component acting by inversion. -/
theorem binary : BinaryStatement.{u} := by
  intro F _ _ d r hr
  have hr0 : r ≠ 0 := by intro h; apply d.ne_zero; rw [← hr, h]; simp
  have hnorm (g : special 0 d) :
      (matrix g.val L L + r * matrix g.val R L) *
        (matrix g.val L L - r * matrix g.val R L) = 1 := by
    rw [← sq_sub_sq, mul_pow, hr]
    exact (binary_columns g).1
  let χ : special 0 d →ₙ* Fˣ :=
    { toFun := fun g => ⟨_, _, hnorm g, by rw [mul_comm]; exact hnorm g⟩
      map_mul' := by
        intro g h
        apply Units.ext
        change matrix (g * h).val L L + r * matrix (g * h).val R L =
          (matrix g.val L L + r * matrix g.val R L) *
            (matrix h.val L L + r * matrix h.val R L)
        obtain ⟨_, hb, he⟩ := binary_columns g
        rw [binary_mul, Matrix.mul_apply, Matrix.mul_apply, binary_sum, binary_sum,
          hb, he, ← hr]
        ring }
  have hinj : Function.Injective χ := by
    intro g h hgh
    have hp : matrix g.val L L + r * matrix g.val R L =
        matrix h.val L L + r * matrix h.val R L := congrArg Units.val hgh
    have hm : matrix g.val L L - r * matrix g.val R L =
        matrix h.val L L - r * matrix h.val R L := congrArg (fun t : Fˣ => (t⁻¹).val) hgh
    have ha : matrix g.val L L = matrix h.val L L := by
      apply mul_left_cancel₀ (two_ne_zero (α := F))
      linear_combination hp + hm
    have hc : matrix g.val R L = matrix h.val R L := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hr0)
      linear_combination hp - hm
    obtain ⟨_, hgb, hge⟩ := binary_columns g
    obtain ⟨_, hhb, hhe⟩ := binary_columns h
    have heq : matrix g.val = matrix h.val := by
      ext i j
      rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
        simp only [hgb, hge, hhb, hhe, ha, hc]
    apply Subtype.ext
    apply Subtype.ext
    exact LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective heq)
  have hsurj : Function.Surjective χ := by
    intro t
    let a := (t.val + (t⁻¹).val) / 2
    let c := (t.val - (t⁻¹).val) / (2 * r)
    have hp : a + r * c = t.val := by unfold a c; field_simp; ring
    have hm : a - r * c = (t⁻¹).val := by unfold a c; field_simp; ring
    have hn : a ^ 2 - d.val * c ^ 2 = 1 := by
      rw [← hr, ← mul_pow, sq_sub_sq, hp, hm]
      exact t.val_inv
    obtain ⟨g, ha, hc⟩ := binary_realize a c hn
    refine ⟨g, Units.ext ?_⟩
    change matrix g.val L L + r * matrix g.val R L = t.val
    rw [ha, hc, hp]
  let e := MulEquiv.ofBijective χ ⟨hinj, hsurj⟩
  refine ⟨e.symm, fun t => ?_⟩
  obtain ⟨g, rfl⟩ := e.surjective t
  rw [e.symm_apply_apply, ← map_inv, e.symm_apply_apply]
  refine ⟨binary_split hr g (e g) rfl rfl, e.injective ?_⟩
  rw [map_inv]
  apply Units.ext
  change matrix (action 0 d (-1) g).val L L + r * matrix (action 0 d (-1) g).val R L =
    matrix g.val L L - r * matrix g.val R L
  rw [(binary_act g).1, (binary_act g).2, mul_neg, sub_eq_add_neg]

end Langlands.Endoscopy.EvenOrthogonal
