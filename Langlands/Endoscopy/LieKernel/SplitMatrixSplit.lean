import Langlands.Endoscopy.LieKernel.SplitMatrixFormula
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantCharacter
import Langlands.GaloisCohomology.Local.Arithmetic.Uniqueness

/-! # Split regular elements of `𝔤𝔩₂` near a regular diagonal element -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology _root_.Polynomial Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

variable {F : Type u} [Field F]

section Bracket

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxRecDepth 4000 in
/-- The bracket in matrix coordinates is the commutator. -/
theorem lie_coord (A B : Matrix (Fin 2) (Fin 2) F) :
    ⁅coord A, coord B⁆ = coord (A * B - B * A) := by
  have h := (GeneralLinear.DualNumber.pointKernelLieEquiv (n := Fin 2) (R := CommRingCat.of F)
    (A := F)).map_lie A B
  rw [Ring.lie_def] at h
  exact h.symm

end Bracket

theorem coord_mem_cartan_diag {p s : F} (hps : p ≠ s) (M : Matrix (Fin 2) (Fin 2) F) :
    coord M ∈ Cartan (G2 F) (coord (Matrix.diagonal ![p, s])) ↔ M 0 1 = 0 ∧ M 1 0 = 0 := by
  rw [OrbitMeasuresProof.mem_cartan, lie_coord, ← coord.map_zero, coord.injective.eq_iff,
    sub_eq_zero, ← commute_diagonal_iff M p s (Ne.isUnit (sub_ne_zero.mpr hps))]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem mem_cartan_diag {p s : F} (hps : p ≠ s) (y : Space (G2 F)) :
    y ∈ Cartan (G2 F) (coord (Matrix.diagonal ![p, s])) ↔
      (coord (F := F)).symm y 0 1 = 0 ∧ (coord (F := F)).symm y 1 0 = 0 := by
  have h := coord_mem_cartan_diag hps ((coord (F := F)).symm y)
  rwa [LinearEquiv.apply_symm_apply] at h

/-- Composition of torus identifications. -/
theorem sendsTorus_trans {x y z : Space (G2 F)} {g h : rationalPoints (G2 F)}
    (h1 : SendsTorus (G2 F) x y g) (h2 : SendsTorus (G2 F) y z h) :
    SendsTorus (G2 F) x z (h * g) := fun t => by
  have e : h * (g * t * g⁻¹) * h⁻¹ = h * g * t * (h * g)⁻¹ := by group
  rw [h1 t, h2, e]

/-- Conjugating a point with the same torus. -/
theorem sendsTorus_smul {x y : Space (G2 F)} (hxy : torus (G2 F) x = torus (G2 F) y)
    (k : rationalPoints (G2 F)) : SendsTorus (G2 F) x (k • y) k := fun t => by
  rw [hxy, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
    inv_smul_smul]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (smul_left_cancel_iff k).mp h

/-- Conjugate diagonal elements have the same entries up to order. -/
theorem eigen_eq {p s p' s' : F} {g h : rationalPoints (G2 F)}
    (H : g • coord (Matrix.diagonal ![p, s]) = h • coord (Matrix.diagonal ![p', s'])) :
    (p' = p ∧ s' = s) ∨ (p' = s ∧ s' = p) := by
  rw [smul_coord, smul_coord] at H
  have H' := coord.injective H
  have htr := congrArg Matrix.trace H'
  have hdet := congrArg Matrix.det H'
  rw [Matrix.trace_units_conj, Matrix.trace_units_conj] at htr
  rw [Matrix.det_units_conj, Matrix.det_units_conj] at hdet
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one] at htr hdet
  simp only [Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero] at hdet
  have hq : (p' - p) * (p' - s) = 0 := by linear_combination (-p') * htr + hdet
  rcases mul_eq_zero.mp hq with h1 | h1
  · left
    exact ⟨by linear_combination h1, by linear_combination -htr - h1⟩
  · right
    exact ⟨by linear_combination h1, by linear_combination -htr - h1⟩

/-- A matrix with the trace and determinant of a regular diagonal matrix is conjugate to it. -/
theorem exists_smul_diag {M : Matrix (Fin 2) (Fin 2) F} {p s : F} (hps : p ≠ s)
    (htr : M.trace = p + s) (hdet : M.det = p * s) :
    ∃ g : rationalPoints (G2 F), g • coord (Matrix.diagonal ![p, s]) = coord M := by
  have hsep : (Matrix.diagonal ![p, s]).charpoly.Separable := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    exact Polynomial.Separable.mul Polynomial.separable_X_sub_C Polynomial.separable_X_sub_C
      (isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hps)))
  have hchar : M.charpoly = (Matrix.diagonal ![p, s]).charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp
  obtain ⟨g, hg⟩ := BaseChange.exists_matrix_conj_of_charpoly_eq_of_separable _ _ hsep hchar
  refine ⟨mat.symm g, ?_⟩
  rw [smul_coord, MulEquiv.apply_symm_apply, hg]

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open scoped LieKernel.Instances

attribute [local instance] locallyOfFiniteType_G2 isModuleTopology_space

/-- A scalar element is not regular: its centralizer is not commutative. -/
theorem not_regular_scalar (p : F) : ¬ Regular (G2 F) (coord (Matrix.diagonal ![p, p])) := by
  intro hx
  have hmem : ∀ g : rationalPoints (G2 F), g ∈ torus (G2 F) (coord (Matrix.diagonal ![p, p])) := by
    intro g
    rw [MulAction.mem_stabilizer_iff, smul_coord, coord.injective.eq_iff, commute_iff_conj_eq]
    have : Matrix.diagonal ![p, p] = Matrix.scalar (Fin 2) p := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [this]
    exact (Matrix.scalar_commute p (fun r => Commute.all p r) _).symm
  have h := OrbitMeasuresProof.torus_comm hx ⟨mat.symm (unip 1), hmem _⟩
    ⟨mat.symm weylMatrix, hmem _⟩
  have h2 := congrArg (fun t : torus (G2 F) (coord (Matrix.diagonal ![p, p])) =>
    ((mat t.val : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp [map_mul, MulEquiv.apply_symm_apply, unip, weylMatrix,
    Matrix.mul_apply, Fin.sum_univ_two] at h2

variable [CharZero F]

omit [CharZero F] in
theorem isOpenMap_units_val : IsOpenMap (Units.val : Fˣ → F) := by
  let : NontriviallyNormedField F := GaloisCohomology.Local.nontriviallyNormedField F
  have : CompleteSpace F := GaloisCohomology.Local.completeSpace_nontriviallyNormedField F
  exact Units.isOpenMap_val

theorem isOpenMap_sq : IsOpenMap (fun x : Fˣ => (x : F) ^ 2) := by
  have hp := KazhdanPatterson.isOpenMap_of_comp_eq_pow (powMonoidHom 2 : Fˣ →* Fˣ)
    (MonoidHom.id Fˣ) continuous_id (fun _ => rfl)
    (KazhdanPatterson.localFieldPowerMapOpenAtOne_units 2 (by norm_num))
  simpa only [Function.comp_def, powMonoidHom_apply, Units.val_pow_eq_pow_val] using
    isOpenMap_units_val.comp hp

/-- The trace-determinant parameters of a point. -/
def params (y : Space (G2 F)) : F × F :=
  (((coord (F := F)).symm y 0 0 + (coord (F := F)).symm y 1 1) / 2,
    (((coord (F := F)).symm y 0 0 + (coord (F := F)).symm y 1 1) / 2) ^ 2 -
      ((coord (F := F)).symm y 0 0 * (coord (F := F)).symm y 1 1 -
        (coord (F := F)).symm y 0 1 * (coord (F := F)).symm y 1 0))

omit [CharZero F] in
theorem continuous_params : Continuous (params (F := F)) := by
  have h00 := continuous_entry (F := F) 0 0
  have h11 := continuous_entry (F := F) 1 1
  have h01 := continuous_entry (F := F) 0 1
  have h10 := continuous_entry (F := F) 1 0
  have hm := (h00.add h11).div_const (2 : F)
  exact hm.prodMk ((hm.pow 2).sub ((h00.mul h11).sub (h01.mul h10)))

/-- Near a regular diagonal element, every point is conjugate to a regular diagonal element
whose entries lie in a prescribed neighborhood of the original entries. -/
theorem eventually_split {c d : F} (hcd : c ≠ d) {A : Set (F × F)} (hA : A ∈ 𝓝 (c, d)) :
    ∀ᶠ y in 𝓝 (coord (Matrix.diagonal ![c, d])), ∃ p s : F, p ≠ s ∧ (p, s) ∈ A ∧
      ∃ g : rationalPoints (G2 F), g • coord (Matrix.diagonal ![p, s]) = y := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  let u₀ : Fˣ := Units.mk0 ((c - d) / 2) (div_ne_zero (sub_ne_zero.mpr hcd) h2)
  let m₀ : F := (c + d) / 2
  let j : F × Fˣ → F × F := fun t => (t.1 + (t.2 : F), t.1 - (t.2 : F))
  have hj : Continuous j := (continuous_fst.add (Units.continuous_val.comp continuous_snd)).prodMk
    (continuous_fst.sub (Units.continuous_val.comp continuous_snd))
  have hj0 : j (m₀, u₀) = (c, d) := by
    simp only [j, m₀, u₀, Units.val_mk0]
    ext <;> field_simp <;> ring
  have hA' : j ⁻¹' A ∈ 𝓝 (m₀, u₀) := hj.continuousAt.preimage_mem_nhds (by rw [hj0]; exact hA)
  let l : F × Fˣ → F × F := Prod.map (id : F → F) (fun x : Fˣ => (x : F) ^ 2)
  have hl : IsOpenMap l := IsOpenMap.id.prodMap isOpenMap_sq
  have hn := hl.image_mem_nhds hA'
  have hl0 : l (m₀, u₀) = params (coord (Matrix.diagonal ![c, d])) := by
    simp only [l, params, m₀, u₀, Prod.map, id, Units.val_mk0, LinearEquiv.symm_apply_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero]
    ext
    · rfl
    · field_simp
      ring
  rw [hl0] at hn
  filter_upwards [continuous_params.continuousAt.preimage_mem_nhds hn] with y hy
  obtain ⟨⟨m, u⟩, hmu, hlq⟩ := hy
  have hm : m = ((coord (F := F)).symm y 0 0 + (coord (F := F)).symm y 1 1) / 2 :=
    congrArg Prod.fst hlq
  have hu : (u : F) ^ 2 = m ^ 2 - ((coord (F := F)).symm y 0 0 * (coord (F := F)).symm y 1 1 -
      (coord (F := F)).symm y 0 1 * (coord (F := F)).symm y 1 0) := by
    have := congrArg Prod.snd hlq
    simp only [l, params, Prod.map] at this
    rw [hm]
    exact this
  refine ⟨m + u, m - u, ?_, hmu, ?_⟩
  · intro h
    apply u.ne_zero
    have : (2 : F) * u = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  · obtain ⟨g, hg⟩ := exists_smul_diag (M := (coord (F := F)).symm y) (p := m + u) (s := m - u)
      (by
        intro h
        apply u.ne_zero
        have : (2 : F) * u = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left h2)
      (by rw [Matrix.trace_fin_two, hm]; field_simp; ring)
      (by rw [Matrix.det_fin_two]; linear_combination hu)
    exact ⟨g, by rw [hg, LinearEquiv.apply_symm_apply]⟩

end Local

end Langlands.Endoscopy.LieKernel.SplitMatrix
