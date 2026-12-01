import Langlands.BaseChange.EllipticRankOneConjugation
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Uniform bounds for elliptic conjugation corrections -/

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Langlands.BaseChange.EllipticHecke

open EllipticRankOne

universe u

variable {F : Type u} {m : ℕ}
local notation "ι" => Fin (m + 1)
local notation "G" => GeneralLinear (m + 1) F
local notation "V" => ι → F
local notation "M" => Matrix ι ι F

section Norm

variable [NontriviallyNormedField F]

/-- The unit sphere for the supremum norm on column vectors. -/
abbrev Sphere (F : Type u) [NontriviallyNormedField F] (m : ℕ) :=
  {v : Fin (m + 1) → F // ‖v‖ = 1}

local notation "S" => Sphere F m

/-- A unit vector, regarded as a nonzero vector. -/
def Sphere.nonzero (v : S) : {v : V // v ≠ 0} :=
  ⟨v.val, fun h => by simpa [h] using v.property⟩

@[simp] theorem Sphere.nonzero_val (v : S) : v.nonzero.val = v.val := rfl

theorem continuous_sphere_nonzero : Continuous (Sphere.nonzero (F := F) (m := m)) :=
  continuous_subtype_val.subtype_mk _

theorem isCompact_unitSphere [ProperSpace F] : IsCompact {v : V | ‖v‖ = 1} := by
  simpa only [Metric.sphere, dist_zero_right] using (isCompact_sphere (0 : V) 1)

/-- The column of the inverse matrix used to select a correction. -/
def inverseColumn (g : G) (j : ι) : V := (g⁻¹).val.col j

theorem continuous_inverseColumn (j : ι) : Continuous (fun g : G => inverseColumn g j) := by
  exact continuous_pi fun i => (Units.continuous_val.comp continuous_inv).matrix_elem i j

theorem inverseColumn_ne_zero (g : G) (j : ι) : inverseColumn g j ≠ 0 := by
  have h : g.val *ᵥ inverseColumn g j = (1 : M).col j := by
    rw [inverseColumn, ← col_mul_eq_mulVec_col, Units.mul_inv]
  intro he
  have hj := congrFun h j
  simp [he, Matrix.col] at hj

/-- The largest column in the inverse, ordered by norm and with ties resolved by index. -/
def LeadingColumn (g : G) (j : ι) : Prop :=
  (∀ k, ‖inverseColumn g k‖ ≤ ‖inverseColumn g j‖) ∧
    ∀ k < j, ‖inverseColumn g k‖ < ‖inverseColumn g j‖

theorem exists_leadingColumn (g : G) : ∃ j, LeadingColumn g j := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j : ι => ‖inverseColumn g j‖) Finset.univ_nonempty
  let t := Finset.univ.filter fun k : ι => ‖inverseColumn g k‖ = ‖inverseColumn g j‖
  have ht : t.Nonempty := ⟨j, by simp [t]⟩
  have he := (Finset.mem_filter.mp (Finset.min'_mem t ht)).2
  refine ⟨t.min' ht, ⟨fun k => he ▸ hj k (Finset.mem_univ _), ?_⟩⟩
  intro k hk
  refine lt_of_le_of_ne (he ▸ hj k (Finset.mem_univ _)) (fun he' => ?_)
  exact (not_le_of_gt hk) (Finset.min'_le t k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans he⟩))

theorem LeadingColumn.unique {g : G} {j k : ι} (hj : LeadingColumn g j)
    (hk : LeadingColumn g k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact ((hk.2 j h).not_ge (hj.1 k)).elim
  · exact h
  · exact ((hj.2 k h).not_ge (hk.1 j)).elim

/-- Any nonzero column admits a rescaling to the unit sphere. -/
theorem exists_sphere_smul {v : V} (hv : v ≠ 0) : ∃ a : Fˣ, ∃ w : S, v = (a : F) • w.val := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : ι => ‖v i‖)
    Finset.univ_nonempty
  have hnorm : ‖v‖ = ‖v i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _))
    (norm_le_pi_norm v i)
  have ha : v i ≠ 0 := by
    intro h
    apply hv
    exact norm_eq_zero.mp (by simpa [h] using hnorm)
  let a := Units.mk0 (v i) ha
  let w : S := ⟨(v i)⁻¹ • v, by rw [norm_smul, norm_inv, hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]⟩
  exact ⟨a, w, by change v = v i • ((v i)⁻¹ • v); rw [smul_smul, mul_inv_cancel₀ ha, one_smul]⟩

variable [IsUltrametricDist F]

private theorem norm_sum_le_of_le {α : Type*} (t : Finset α) (f : α → F) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ i ∈ t, ‖f i‖ ≤ r) : ‖∑ i ∈ t, f i‖ ≤ r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hr
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf _ (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Matrices with entries in the closed unit ball. -/
def IntegralEntries (h : G) : Prop := ∀ i j, ‖h.val i j‖ ≤ 1

private theorem norm_mulVec_le {A : M} (hA : ∀ i j, ‖A i j‖ ≤ 1) (v : V) : ‖A *ᵥ v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖∑ j, A i j * v j‖ ≤ ‖v‖
  apply norm_sum_le_of_le _ _ (norm_nonneg _)
  intro j _
  rw [norm_mul, ← one_mul ‖v‖]
  exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one

/-- An invertible integral matrix with integral inverse acts isometrically on the columns. -/
theorem isometry_mulVec {h : G} (hh : IntegralEntries h) (hi : IntegralEntries h⁻¹) :
    Isometry (fun v : V => h.val *ᵥ v) := by
  have hnorm (v : V) : ‖h.val *ᵥ v‖ = ‖v‖ := by
    apply le_antisymm (norm_mulVec_le hh v)
    have he := norm_mulVec_le hi (h.val *ᵥ v)
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using he
  apply Isometry.of_dist_eq
  intro v w
  rw [dist_eq_norm, dist_eq_norm, ← mulVec_sub, hnorm]

private theorem isOpen_integralEntries : IsOpen {h : G | IntegralEntries h} := by
  rw [show {h : G | IntegralEntries h} = ⋂ i : ι, ⋂ j : ι,
    (fun h : G => h.val i j) ⁻¹' Metric.closedBall (0 : F) 1 by
      ext h; simp [IntegralEntries, dist_zero_right]]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (Units.continuous_val.matrix_elem i j)

omit [IsUltrametricDist F] in
private theorem one_integralEntries : IntegralEntries (1 : G) := by
  intro i j
  classical
  simp only [Units.val_one, Matrix.one_apply]
  split <;> simp

omit [IsUltrametricDist F] in
private theorem exists_entry_ball (K : OpenSubgroup G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : G, (∀ i j, ‖g.val i j - (1 : M) i j‖ < ε) → g ∈ K := by
  have : IsModuleTopology F M := inferInstanceAs (IsModuleTopology F (ι → ι → F))
  have he := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := M)
  have ho : IsOpen ((Units.val : G → M) '' (K : Set G)) := he.isOpenMap _ K.isOpen
  let e : (ι → ι → F) → M := Matrix.of
  have hE : Continuous e := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply i)
  have h₁ : (fun i j => (1 : M) i j) ∈ e ⁻¹' ((Units.val : G → M) '' (K : Set G)) :=
    ⟨1, K.one_mem, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (ho.preimage hE) _ h₁
  refine ⟨ε, hε, fun g hg => ?_⟩
  have hm : (fun i j => g.val i j) ∈ Metric.ball (fun i j => (1 : M) i j) ε := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    exact (pi_norm_lt_iff hε).mpr (hg i)
  obtain ⟨g', hg', he'⟩ := hb hm
  exact (Units.val_injective he') ▸ hg'

/-- Control of the corrected conjugate at a largest column of the inverse conjugator. -/
theorem norm_conj_correction_sub_one (A B : Elliptic F m) (g : G) {j : ι}
    (hj : LeadingColumn g j) (a : Fˣ) (v : S) (hv : inverseColumn g j = (a : F) • v.val)
    (i k : ι) :
    let h := correction A B v.nonzero
    ‖(g * (h * B.val * h⁻¹ * A.val⁻¹) * g⁻¹).val i k - (1 : M) i k‖ ≤
      ‖errorRow A B v.nonzero‖ := by
  let h := correction A B v.nonzero
  let r := errorRow A B v.nonzero
  have hcol : g.val *ᵥ inverseColumn g j = (1 : M).col j := by
    rw [inverseColumn, ← col_mul_eq_mulVec_col, Units.mul_inv]
  have hgvec : g.val *ᵥ v.val = (a : F)⁻¹ • (1 : M).col j := by
    rw [hv, mulVec_smul] at hcol
    rw [← hcol, smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]
  have ha : ‖(a : F)‖ ≠ 0 := norm_ne_zero_iff.mpr a.ne_zero
  have hbound (l k : ι) : ‖(g⁻¹).val l k‖ ≤ ‖(a : F)‖ := by
    calc
      _ ≤ ‖inverseColumn g k‖ := norm_le_pi_norm _ _
      _ ≤ ‖inverseColumn g j‖ := hj.1 k
      _ = _ := by rw [hv, norm_smul, v.property, mul_one]
  have hrow : ‖(r ᵥ* (g⁻¹).val) k‖ ≤ ‖r‖ * ‖(a : F)‖ := by
    change ‖∑ l, r l * (g⁻¹).val l k‖ ≤ _
    apply norm_sum_le_of_le _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro l _
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm r l) (hbound l k) (norm_nonneg _) (norm_nonneg _)
  have hentry : ‖(1 : M).col j i‖ ≤ 1 := one_integralEntries i j
  change ‖(g.val * (h * B.val * h⁻¹ * A.val⁻¹).val * (g⁻¹).val) i k - (1 : M) i k‖ ≤ ‖r‖
  rw [correction_mul_inv A B v.nonzero, Sphere.nonzero_val]
  simp only [mul_add, add_mul, mul_one, Units.mul_inv, Matrix.add_apply, add_sub_cancel_left]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMulVec_apply, hgvec, Pi.smul_apply,
    smul_eq_mul, norm_mul, norm_mul, norm_inv]
  calc
    _ ≤ (‖(a : F)‖⁻¹ * 1) * (‖r‖ * ‖(a : F)‖) := mul_le_mul
      (mul_le_mul_of_nonneg_left hentry (by positivity)) hrow (norm_nonneg _) (by positivity)
    _ = ‖r‖ := by field_simp

end Norm

section LocalField

variable [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local notation "S" => Sphere F m

/-- One compact open subgroup bounds the corrections on a neighborhood of an elliptic matrix.
The row errors are uniformly small on the unit sphere throughout that neighborhood. -/
theorem exists_uniform_correction (A : Elliptic F m) (K : OpenSubgroup G) :
    ∃ (H : OpenSubgroup G) (U : Set (Elliptic F m)), IsCompact (H : Set G) ∧
      (∀ h ∈ H, IntegralEntries h) ∧ IsOpen U ∧ A ∈ U ∧
      ∀ B ∈ U, ∀ v : S, correction A B v.nonzero ∈ H ∧
        ∀ (g : G) (j : ι) (a : Fˣ), LeadingColumn g j →
          inverseColumn g j = (a : F) • v.val →
          let h := correction A B v.nonzero
          g * (h * B.val * h⁻¹ * A.val⁻¹) * g⁻¹ ∈ K := by
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_unitSphere
  obtain ⟨H, hH, hH'⟩ := LocalFieldTopology.generalLinear_compactOpen F (m + 1)
    _ (isOpen_integralEntries.mem_nhds one_integralEntries)
  obtain ⟨ε, hε, hK⟩ := exists_entry_ball K
  have hmap : Continuous (fun p : Elliptic F m × S => (p.1, p.2.nonzero)) :=
    continuous_fst.prodMk (continuous_sphere_nonzero.comp continuous_snd)
  have hh : Continuous (fun p : Elliptic F m × S => correction A p.1 p.2.nonzero) := by
    change Continuous ((fun p : Elliptic F m × {v : V // v ≠ 0} => correction A p.1 p.2) ∘
      (fun p : Elliptic F m × S => (p.1, p.2.nonzero)))
    exact (continuous_correction A).comp hmap
  have hr : Continuous (fun p : Elliptic F m × S => ‖errorRow A p.1 p.2.nonzero‖) := by
    apply Continuous.norm
    change Continuous ((fun p : Elliptic F m × {v : V // v ≠ 0} => errorRow A p.1 p.2) ∘
      (fun p : Elliptic F m × S => (p.1, p.2.nonzero)))
    exact (continuous_errorRow A).comp hmap
  let N : Set (Elliptic F m × S) := {p | correction A p.1 p.2.nonzero ∈ H ∧
    ‖errorRow A p.1 p.2.nonzero‖ < ε}
  have hN : IsOpen N := (H.isOpen.preimage hh).inter (isOpen_lt hr continuous_const)
  have hprod : {A} ×ˢ (univ : Set S) ⊆ N := by
    rintro ⟨B, v⟩ ⟨hB, _⟩
    have he : B = A := hB
    subst B
    simpa [N] using hε
  obtain ⟨U, W, hU, _, hAU, hSW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hN hprod
  refine ⟨H, U, hH, fun h hh => hH' hh, hU, hAU rfl, fun B hB v => ?_⟩
  have hp := hUW (show (B, v) ∈ U ×ˢ W from ⟨hB, hSW (mem_univ _)⟩)
  exact ⟨hp.1, fun g j a hj hv => hK _ fun i k =>
    (norm_conj_correction_sub_one A B g hj a v hv i k).trans_lt hp.2⟩

end LocalField

end Langlands.BaseChange.EllipticHecke
