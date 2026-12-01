import Langlands.BaseChange.EllipticHeckeUniformCorrection
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Cells of inverse column directions in the central quotient -/

noncomputable section

open Filter Matrix Set Topology
open scoped Pointwise

namespace Langlands.BaseChange.EllipticHecke

universe u

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] {m : ℕ}
local notation "ι" => Fin (m + 1)
local notation "G" => GeneralLinear (m + 1) F
local notation "V" => ι → F
local notation "M" => Matrix ι ι F
local notation "Z" => Subgroup.center G
local notation "Q" => G ⧸ Z
local notation "S" => Sphere F m
local notation "π" => (QuotientGroup.mk' Z)

private theorem isOpen_leadingColumn (j : ι) : IsOpen {g : G | LeadingColumn g j} := by
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  have he : ∀ k : ι, ∀ᶠ h in 𝓝 g, ‖inverseColumn h k‖ = ‖inverseColumn g k‖ := by
    intro k
    have ho := IsUltrametricDist.isOpen_sphere (0 : V)
      (norm_ne_zero_iff.mpr (inverseColumn_ne_zero g k))
    have hm : g ∈ (fun h => inverseColumn h k) ⁻¹' Metric.sphere 0 ‖inverseColumn g k‖ := by
      simp
    filter_upwards [(ho.preimage (continuous_inverseColumn k)).mem_nhds hm] with h hh
    simpa only [mem_preimage, Metric.mem_sphere, dist_zero_right] using hh
  filter_upwards [Filter.eventually_all.mpr he] with h hh
  change LeadingColumn g j at hg
  simpa only [LeadingColumn, hh] using hg

private def scalarSaturation (t : Set V) : Set V := ⋃ a : Fˣ, (a : F) • t

omit [IsUltrametricDist F] in
private theorem mem_scalarSaturation {t : Set V} {v : V} :
    v ∈ scalarSaturation t ↔ ∃ a : Fˣ, ∃ u ∈ t, (a : F) • u = v := by
  simp only [scalarSaturation, mem_iUnion, mem_smul_set]

omit [IsUltrametricDist F] in
private theorem scalarSaturation_smul (t : Set V) (a : Fˣ) :
    scalarSaturation ((a : F) • t) = scalarSaturation t := by
  ext v
  simp only [mem_scalarSaturation, mem_smul_set]
  constructor
  · rintro ⟨b, u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨b * a, w, hw, by rw [Units.val_mul, mul_smul]⟩
  · rintro ⟨b, w, hw, rfl⟩
    exact ⟨b * a⁻¹, (a : F) • w, ⟨w, hw, rfl⟩, by
      rw [← mul_smul, ← Units.val_mul, inv_mul_cancel_right]⟩

omit [IsUltrametricDist F] in
private theorem smul_mem_scalarSaturation_iff (a : Fˣ) {t : Set V} {v : V} :
    (a : F) • v ∈ scalarSaturation t ↔ v ∈ scalarSaturation t := by
  constructor
  · rintro hv
    obtain ⟨b, u, hu, he⟩ := mem_scalarSaturation.mp hv
    refine mem_scalarSaturation.mpr ⟨a⁻¹ * b, u, hu, ?_⟩
    rw [Units.val_mul, mul_smul, he, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · rintro hv
    obtain ⟨b, u, hu, rfl⟩ := mem_scalarSaturation.mp hv
    exact mem_scalarSaturation.mpr ⟨a * b, u, hu, by rw [Units.val_mul, mul_smul]⟩

private def directionBall (δ : ℝ) (w : S) : Set V := scalarSaturation (Metric.ball w.val δ)

omit [IsUltrametricDist F] in
private theorem isOpen_directionBall (δ : ℝ) (w : S) : IsOpen (directionBall δ w) := by
  unfold directionBall scalarSaturation
  exact isOpen_iUnion fun a => Metric.isOpen_ball.smul₀ a.ne_zero

private theorem norm_eq_one_of_mem_ball {δ : ℝ} (hδ : δ ≤ 1) {w : S} {v : V}
    (hv : v ∈ Metric.ball w.val δ) : ‖v‖ = 1 := by
  have hd : dist v w.val < max (dist v 0) (dist w.val 0) :=
    (Metric.mem_ball.mp hv).trans_le (hδ.trans (by
      rw [dist_zero_right w.val, w.property]
      exact le_max_right _ _))
  have he : dist v 0 = dist w.val 0 := by
    by_contra hn
    have hm := IsUltrametricDist.dist_eq_max_of_dist_ne_dist v 0 w.val (by simpa only [dist_comm 0 w.val] using hn)
    rw [dist_comm 0 w.val] at hm
    exact hd.ne hm
  simpa only [dist_zero_right, w.property] using he

private theorem mem_directionBall_iff {δ : ℝ} (hδ : δ ≤ 1) {w : S} {z : V} :
    z ∈ directionBall δ w ↔ ∃ a : Fˣ, ∃ v : S, z = (a : F) • v.val ∧ dist v w < δ := by
  rw [directionBall, mem_scalarSaturation]
  constructor
  · rintro ⟨a, v, hv, he⟩
    exact ⟨a, ⟨v, norm_eq_one_of_mem_ball hδ hv⟩, he.symm, hv⟩
  · rintro ⟨a, v, he, hv⟩
    exact ⟨a, v.val, hv, he.symm⟩

private theorem directionBall_eq_of_mem {δ : ℝ} (hδ : δ ≤ 1) {w w' : S} {z : V}
    (hz : z ∈ directionBall δ w) (hz' : z ∈ directionBall δ w') :
    directionBall δ w = directionBall δ w' := by
  obtain ⟨a, v, ha, hv⟩ := (mem_directionBall_iff hδ).mp hz
  obtain ⟨b, v', hb, hv'⟩ := (mem_directionBall_iff hδ).mp hz'
  have hnormA : ‖z‖ = ‖(a : F)‖ := by rw [ha, norm_smul, v.property, mul_one]
  have hnormB : ‖z‖ = ‖(b : F)‖ := by rw [hb, norm_smul, v'.property, mul_one]
  have heq : ‖(a : F)‖ = ‖(b : F)‖ := hnormA.symm.trans hnormB
  have h1 : z ∈ (a : F) • Metric.ball w.val δ := ⟨v.val, hv, ha.symm⟩
  have h2 : z ∈ (b : F) • Metric.ball w'.val δ := ⟨v'.val, hv', hb.symm⟩
  have hball : (a : F) • Metric.ball w.val δ = (b : F) • Metric.ball w'.val δ := by
    rw [_root_.smul_ball a.ne_zero] at h1 ⊢
    rw [_root_.smul_ball b.ne_zero, ← heq] at h2 ⊢
    exact (IsUltrametricDist.ball_eq_of_mem h1).trans (IsUltrametricDist.ball_eq_of_mem h2).symm
  unfold directionBall
  rw [← scalarSaturation_smul _ a, hball, scalarSaturation_smul _ b]

omit [IsUltrametricDist F] in
private theorem inverseColumn_mul (g h : G) (j : ι) :
    inverseColumn (g * h) j = (h⁻¹).val *ᵥ inverseColumn g j := by
  rw [inverseColumn, _root_.mul_inv_rev, Units.val_mul, col_mul_eq_mulVec_col]
  rfl

omit [IsUltrametricDist F] in
private theorem mulVec_inv_fixed {h : G} {v : V} (hv : h.val *ᵥ v = v) :
    (h⁻¹).val *ᵥ v = v := by
  calc
    _ = (h⁻¹).val *ᵥ (h.val *ᵥ v) := by rw [hv]
    _ = _ := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

private theorem mulVec_mem_directionBall {δ : ℝ} {w : S} {h : G}
    (hh : IntegralEntries h) (hi : IntegralEntries h⁻¹) (hw : h.val *ᵥ w.val = w.val)
    {v : V} (hv : v ∈ directionBall δ w) : h.val *ᵥ v ∈ directionBall δ w := by
  obtain ⟨a, u, hu, rfl⟩ := mem_scalarSaturation.mp hv
  refine mem_scalarSaturation.mpr ⟨a, h.val *ᵥ u, ?_, (mulVec_smul _ _ _).symm⟩
  rw [Metric.mem_ball, ← hw, (isometry_mulVec hh hi).dist_eq]
  exact hu

private theorem mem_directionBall_mulVec_iff {δ : ℝ} {w : S} {h : G}
    (hh : IntegralEntries h) (hi : IntegralEntries h⁻¹) (hw : h.val *ᵥ w.val = w.val) (v : V) :
    h.val *ᵥ v ∈ directionBall δ w ↔ v ∈ directionBall δ w := by
  refine ⟨fun hv => ?_, mulVec_mem_directionBall hh hi hw⟩
  have he := mulVec_mem_directionBall hi (by simpa only [inv_inv] using hh) (mulVec_inv_fixed hw) hv
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using he

private def columnCell (δ : ℝ) (j : ι) (w : S) : Set G :=
  {g | LeadingColumn g j ∧ inverseColumn g j ∈ directionBall δ w}

private theorem isOpen_columnCell (δ : ℝ) (j : ι) (w : S) : IsOpen (columnCell δ j w) :=
  (isOpen_leadingColumn j).inter ((isOpen_directionBall δ w).preimage (continuous_inverseColumn j))

omit [IsUltrametricDist F] in
private theorem mem_columnCell_mul_center_iff {δ : ℝ} {j : ι} {w : S} (g : G) {z : G}
    (hz : z ∈ Z) : g * z ∈ columnCell δ j w ↔ g ∈ columnCell δ j w := by
  have hz' := (Subgroup.center G).inv_mem hz
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz'
  obtain ⟨a, ha⟩ := hz'
  have hmat : (z⁻¹).val = (a : F) • (1 : M) := by
    rw [← ha, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have hcol (k : ι) : inverseColumn (g * z) k = (a : F) • inverseColumn g k := by
    rw [inverseColumn_mul, hmat, smul_mulVec, one_mulVec]
  have ha0 : 0 < ‖(a : F)‖ := norm_pos_iff.mpr a.ne_zero
  simp only [columnCell, mem_ofPred_eq, LeadingColumn, hcol, norm_smul,
    mul_le_mul_iff_right₀ ha0, mul_lt_mul_iff_right₀ ha0, directionBall, smul_mem_scalarSaturation_iff]

/-- The open cell selecting column `j` and inverse column directions meeting the ball at `w`. -/
def cell (δ : ℝ) (j : ι) (w : S) : Set Q := π '' columnCell δ j w

omit [IsUltrametricDist F] in
private theorem mk_mem_cell_columnCell {δ : ℝ} {j : ι} {w : S} {g : G} :
    π g ∈ cell δ j w ↔ g ∈ columnCell δ j w := by
  constructor
  · rintro ⟨g', hg', h⟩
    obtain ⟨z, hz, rfl⟩ := (QuotientGroup.mk'_eq_mk' (N := Z)).mp h
    exact (mem_columnCell_mul_center_iff g' hz).mpr hg'
  · exact fun hg => mem_image_of_mem _ hg

/-- Membership gives a normalized leading inverse column in the ball at the cell's center. -/
theorem mk_mem_cell_iff {δ : ℝ} (hδ : δ ≤ 1) {j : ι} {w : S} {g : G} :
    π g ∈ cell δ j w ↔ LeadingColumn g j ∧
      ∃ a : Fˣ, ∃ v : S, inverseColumn g j = (a : F) • v.val ∧ dist v w < δ := by
  rw [mk_mem_cell_columnCell]
  exact and_congr_right (fun _ => mem_directionBall_iff hδ)

theorem isOpen_cell (δ : ℝ) (j : ι) (w : S) : IsOpen (cell δ j w) :=
  QuotientGroup.isOpenMap_coe _ (isOpen_columnCell δ j w)

/-- Right translation by an integral isometry fixing the cell's center preserves the cell. -/
theorem preimage_mul_cell (δ : ℝ) (j : ι) (w : S) {h : G}
    (hh : IntegralEntries h) (hi : IntegralEntries h⁻¹) (hw : h.val *ᵥ w.val = w.val) :
    (fun q : Q => q * π h) ⁻¹' cell δ j w = cell δ j w := by
  ext q
  refine Quotient.inductionOn q fun g => ?_
  change π g * π h ∈ cell δ j w ↔ π g ∈ cell δ j w
  rw [← map_mul, mk_mem_cell_columnCell, mk_mem_cell_columnCell]
  have hI := isometry_mulVec hi (by simpa only [inv_inv] using hh)
  have he (k : ι) : ‖inverseColumn (g * h) k‖ = ‖inverseColumn g k‖ := by
    rw [inverseColumn_mul, ← dist_zero_right, ← dist_zero_right (inverseColumn g k),
      ← mulVec_zero (h⁻¹).val, hI.dist_eq, mulVec_zero]
  simp only [columnCell, mem_ofPred_eq, LeadingColumn, he]
  rw [inverseColumn_mul, mem_directionBall_mulVec_iff hi (by simpa only [inv_inv] using hh)
    (mulVec_inv_fixed hw)]

private theorem cell_eq_of_mem {δ : ℝ} (hδ : δ ≤ 1) {j k : ι} {w w' : S} {q : Q}
    (hq : q ∈ cell δ j w) (hq' : q ∈ cell δ k w') : cell δ j w = cell δ k w' := by
  revert hq hq'
  refine Quotient.inductionOn q fun g hq hq' => ?_
  change π g ∈ cell δ j w at hq
  change π g ∈ cell δ k w' at hq'
  obtain ⟨hj, hw⟩ := mk_mem_cell_columnCell.mp hq
  obtain ⟨hk, hw'⟩ := mk_mem_cell_columnCell.mp hq'
  have hjk := hj.unique hk
  subst k
  have he := directionBall_eq_of_mem hδ hw hw'
  simp only [cell, columnCell, he]

/-- Finitely many distinct cells cover the central quotient. -/
theorem exists_cell_cover [ProperSpace F] {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ t : Finset (Set Q), (∀ s ∈ t, ∃ (j : ι) (w : S), s = cell δ j w) ∧
      (↑t : Set (Set Q)).PairwiseDisjoint id ∧ (⋃ s ∈ t, s) = univ := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_unitSphere
  have hball : (univ : Set S) ⊆ ⋃ w : S, Metric.ball w δ := by
    intro v _
    exact mem_iUnion.mpr ⟨v, Metric.mem_ball_self hδ⟩
  obtain ⟨W, hW⟩ := isCompact_univ.elim_finite_subcover (fun w : S => Metric.ball w δ)
    (fun _ => Metric.isOpen_ball) hball
  let t := (Finset.univ.product W).image fun p : ι × S => cell δ p.1 p.2
  have chooseCell : ∀ s ∈ t, ∃ (j : ι) (w : S), s = cell δ j w := by
    intro s hs
    obtain ⟨⟨j, w⟩, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨j, w, rfl⟩
  refine ⟨t, chooseCell, ?_, eq_univ_of_forall fun q => ?_⟩
  · intro s hs s' hs' hne
    obtain ⟨j, w, rfl⟩ := chooseCell s hs
    obtain ⟨k, w', rfl⟩ := chooseCell s' hs'
    exact Set.disjoint_left.mpr fun _ h h' => hne (cell_eq_of_mem hδ' h h')
  · refine Quotient.inductionOn q fun g => ?_
    obtain ⟨j, hj⟩ := exists_leadingColumn g
    obtain ⟨a, v, hv⟩ := exists_sphere_smul (inverseColumn_ne_zero g j)
    obtain ⟨w, hw, hdist⟩ := mem_iUnion₂.mp (hW (mem_univ v))
    refine mem_iUnion₂.mpr ⟨cell δ j w, Finset.mem_image.mpr
      ⟨(j, w), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩, ?_⟩
    exact (mk_mem_cell_iff hδ').mpr ⟨hj, a, v, hv, hdist⟩

end Langlands.BaseChange.EllipticHecke
