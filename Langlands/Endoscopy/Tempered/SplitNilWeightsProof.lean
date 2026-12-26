import Langlands.Endoscopy.Tempered.SplitNilWeightsStatement
import Langlands.Endoscopy.Tempered.GradedAxesProof
import Langlands.Endoscopy.Tempered.SkewImageProof
import Langlands.Endoscopy.Generic.SkewGradingProof

/-! # Integral nilpotent weights and the tangent space to the orbit

A skew grading of the nilpotent (`Generic.skewGrading`) is straightened by one
element of the lattice stabilizer (`gradedAxes`, the integral flag argument).
The commutator criterion `skewImage` then lifts every skew matrix whose
conjugate strictly raises the resulting coordinate weights. -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open _root_.Matrix Tempered
namespace SplitNilWeights

variable {F : Type} [Field F] {b : Family} {n : ℕ}

/-- Pairing with the opposite axis detects every coordinate. -/
private theorem nonsingular : (form b n F).Nondegenerate := by
  intro v hv
  ext j
  have h := hv (Pi.single j.rev 1)
  rw [form_single_right, Fin.rev_rev, mul_one] at h
  exact (mul_eq_zero.mp h).resolve_right (Units.ne_zero _)

/-- The Gram matrix is symmetric for `oddSO` and skew-symmetric for `sp`. -/
private theorem symmetry (b : Family) (n : ℕ) :
    (gram b n F)ᵀ = gram b n F ∨ (gram b n F)ᵀ = -gram b n F := by
  cases b with
  | oddSO =>
    left
    ext i j
    rw [transpose_apply, gram_swap]
    simp [formSign]
  | sp =>
    right
    ext i j
    rw [transpose_apply, gram_swap]
    simp [formSign]

variable [CharZero F] [ValuativeRel F]

/-- The elements of `points b n F` preserving `modelLattice` in both directions. -/
private def stabilizer (b : Family) (n : ℕ) (F : Type) [Field F] [CharZero F]
    [ValuativeRel F] : Subgroup (points b n F) where
  carrier := {k | ∀ v, k.val.val *ᵥ v ∈ modelLattice b n F ↔ v ∈ modelLattice b n F}
  one_mem' := by
    intro v
    change (1 : Mat b n F) *ᵥ v ∈ _ ↔ _
    rw [one_mulVec]
  mul_mem' {k l} hk hl := by
    intro v
    change (k.val.val * l.val.val) *ᵥ v ∈ _ ↔ _
    rw [← mulVec_mulVec, hk, hl]
  inv_mem' {k} hk := by
    intro v
    have h := hk ((k.val⁻¹).val *ᵥ v)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
    exact h.symm

/-- Line reduction inside the lattice stabilizer, from `exists_carries` and
`exists_mem_points`. -/
private theorem reduce (b : Family) (n : ℕ) :
    (coordinates b n F).ReducesLines (stabilizer b n F) := by
  intro i hi z hz0 hzz hz
  obtain ⟨μ, hμ⟩ := exists_carries hi hz0 hzz hz
  obtain ⟨g, hgP, hgL, hgf, hgz⟩ := exists_mem_points hi hμ
  refine ⟨⟨⟨g, hgP⟩, hgL⟩, ?_, fun j hj => ?_⟩
  · rw [mem_initialFlag_iff]
    intro a j hj hja
    change (g : Mat b n F) a j = 0
    have := congrFun (hgf j hj) a
    rw [mulVec_single_one] at this
    exact this.trans (Pi.single_eq_of_ne (ne_of_gt hja) _)
  · change ((g : Mat b n F) *ᵥ z) j = 0
    rw [hgz, Pi.smul_apply, Pi.single_eq_of_ne (ne_of_gt hj), smul_zero]

omit [CharZero F] [ValuativeRel F] in
/-- Away from the hyperbolic pairs the form is anisotropic. -/
private theorem middle (z : Index b n → F) (hz : form b n F z z = 0)
    (hm : ∀ j : Index b n, j.val < n → z j = 0 ∧ z j.rev = 0) : z = 0 := by
  by_contra h
  obtain ⟨a, ha, hza⟩ := exists_ne_rev h hz
  apply hza
  by_cases he : a.val < n
  · exact (hm a he).1
  have hs : size b n ≤ 2 * n + 1 := by cases b <;> simp [size]
  have har : a.rev.val < n := by
    have hne : a.val ≠ a.rev.val := fun e => ha (Fin.ext e)
    rw [Fin.val_rev] at hne ⊢
    omega
  simpa using (hm a.rev har).2

section
omit [CharZero F] [ValuativeRel F]

variable {N : ℕ} (W : ℤ → Submodule F (Fin N → F)) (k : (Matrix (Fin N) (Fin N) F)ˣ)
  (d : Fin N → ℤ)
  (hc : ∀ a : ℤ, ∀ x : Fin N → F, x ∈ gradeAtLeast W a ↔
    ∀ j, d j < a → (k.val *ᵥ x) j = 0)

/-- A weight space of weight at least `a` lies in `gradeAtLeast W a`. -/
private theorem le_grade {i a : ℤ} (ha : a ≤ i) : W i ≤ gradeAtLeast W a :=
  le_iSup (fun j : {j : ℤ // a ≤ j} => W j.val) ⟨i, ha⟩

include hc in
/-- An operator raising the grading by two raises the coordinate weights by
at least two after conjugation by `k`. -/
private theorem raises (x : Matrix (Fin N) (Fin N) F)
    (hx : ∀ i : ℤ, ∀ u ∈ W i, x *ᵥ u ∈ W (i + 2)) (i j : Fin N)
    (hij : (k.val * x * (k⁻¹).val) i j ≠ 0) : d j + 2 ≤ d i := by
  by_contra! hl
  have h : (k⁻¹).val *ᵥ Pi.single j 1 ∈ gradeAtLeast W (d j) := by
    apply (hc _ _).mpr
    intro a ha
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec, Pi.single_eq_of_ne (show a ≠ j by
      rintro rfl
      exact lt_irrefl _ ha)]
  have hh : x *ᵥ ((k⁻¹).val *ᵥ Pi.single j 1) ∈ gradeAtLeast W (d j + 2) := by
    refine Submodule.iSup_induction _
      (motive := fun u => x *ᵥ u ∈ gradeAtLeast W (d j + 2)) h ?_ ?_ ?_
    · intro a u hu
      exact le_grade W (add_le_add_left a.property 2) (hx a.val u hu)
    · rw [mulVec_zero]
      exact Submodule.zero_mem _
    · intro u v hu hv
      rw [mulVec_add]
      exact Submodule.add_mem _ hu hv
  have he := (hc _ _).mp hh i hl
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one] at he
  exact hij he

include hc in
/-- If the conjugate of `z` strictly raises the coordinate weights, then
`z` maps `W j` into `gradeAtLeast W (j + 1)`, which is orthogonal to `W i`
whenever `0 ≤ i + j`. -/
private theorem orthogonal (B z : Matrix (Fin N) (Fin N) F)
    (ho : ∀ i j : ℤ, i + j ≠ 0 → ∀ u ∈ W i, ∀ v ∈ W j, u ⬝ᵥ B *ᵥ v = 0)
    (hz : ∀ i j, (k.val * z * (k⁻¹).val) i j ≠ 0 → d j < d i)
    (i j : ℤ) (hij : 0 ≤ i + j) (u : Fin N → F) (hu : u ∈ W i)
    (v : Fin N → F) (hv : v ∈ W j) : u ⬝ᵥ B *ᵥ (z *ᵥ v) = 0 := by
  have hv' := (hc j v).mp (le_grade W le_rfl hv)
  have h : z *ᵥ v ∈ gradeAtLeast W (j + 1) := by
    apply (hc _ _).mpr
    intro a ha
    have he : k.val *ᵥ (z *ᵥ v) = (k.val * z * (k⁻¹).val) *ᵥ (k.val *ᵥ v) := by
      rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one]
    rw [he, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hzero : (k.val * z * (k⁻¹).val) a t = 0
    · exact mul_eq_zero_of_left hzero _
    · exact mul_eq_zero_of_right _ (hv' t (by have := hz a t hzero; omega))
  refine Submodule.iSup_induction _ (motive := fun v' => u ⬝ᵥ B *ᵥ v' = 0) h ?_ ?_ ?_
  · intro a w hw
    exact ho i a.val (by have := a.property; omega) u hu w hw
  · rw [mulVec_zero, dotProduct_zero]
  · intro x y hx hy
    rw [mulVec_add, dotProduct_add, hx, hy, zero_add]

end
end SplitNilWeights

open SplitNilWeights in
theorem splitNilWeights : SplitNilWeightsStatement := by
  intro F _ _ _ b n
  let _ := adjointAction b n F
  intro x hx
  have hB : IsUnit (gram b n F) := by
    rw [← coe_gramUnit]
    exact (gramUnit b n F).isUnit
  obtain ⟨h, hh, -, ht, hi, hr, ho, hp⟩ :=
    Generic.skewGrading (gram b n F) x.val hB (symmetry _ _) hx x.property
  let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : F)
  obtain ⟨k, d, hd, -, hc⟩ :=
    gradedAxes (coordinates b n F) (stabilizer b n F) (reduce b n)
      nonsingular middle W ht hi ho
  refine ⟨k.val, d, k.property, hd, raises W k.val.val d hc x.val hr, ?_⟩
  intro z hz
  have hl : ∀ a : ℤ, 0 < a → ∀ t : Mat b n F, tᵀ * gram b n F + gram b n F * t = 0 →
      h * t - t * h = (a : F) • t →
      ∃ y : Mat b n F, yᵀ * gram b n F + gram b n F * y = 0 ∧
        x.val * y - y * x.val = t := by
    intro a ha t ht he
    obtain ⟨y, hy, -, e⟩ := hp a ha t ht he
    exact ⟨y, hy, e⟩
  obtain ⟨y, hy, he⟩ := skewImage _ _ _ hB hh ht hl z.val z.property
    (orthogonal W k.val.val d hc _ z.val ho hz)
  refine ⟨-⟨y, hy⟩, ?_⟩
  change z.val = -y * x.val - x.val * -y
  rw [neg_mul, mul_neg, neg_sub_neg, he]

end Langlands.Endoscopy.SplitBC
