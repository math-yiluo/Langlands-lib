import Langlands.BaseChange.Unitary.SimilitudeSplitBorel

/-! # The split torus coordinates and their hyperspecial level -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Topology
open Langlands.GeneralLinear (BlockShape)

namespace Langlands.BaseChange.Unitary.SimilitudeModel.SplitCoefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}
  (P : C.SplitCoefficients)

omit [TopologicalSpace S] in
private abbrev splitDiagonalUnits : (Fin n → Sˣ) →* GeneralLinear n S :=
  ((BlockShape.singletons n).leviEmbedding S).comp (BlockShape.singletonLevi S)

omit [TopologicalSpace S] in
private theorem splitDiagonalUnits_val (d : Fin n → Sˣ) :
    (splitDiagonalUnits d).val = Matrix.diagonal (fun i => (d i).val) :=
  BlockShape.leviEmbedding_singletonLevi_val S d

omit [TopologicalSpace S] in
private theorem splitDiagonalUnits_inv (d : Fin n → Sˣ) :
    ((splitDiagonalUnits d)⁻¹).val = Matrix.diagonal (fun i => ((d i)⁻¹).val) := by
  rw [← map_inv, splitDiagonalUnits_val]
  rfl

private theorem continuous_splitDiagonalUnits :
    Continuous (splitDiagonalUnits (S := S) (n := n)) := by
  apply Units.continuous_iff.mpr
  constructor
  · simpa only [Function.comp_def, splitDiagonalUnits_val] using
      (continuous_pi fun i : Fin n => Units.continuous_val.comp
        (continuous_apply i : Continuous (fun d : Fin n → Sˣ => d i))).matrix_diagonal
  · change Continuous (fun d : Fin n → Sˣ => ((splitDiagonalUnits d)⁻¹).val)
    simpa only [splitDiagonalUnits_inv, Function.comp_def] using
      (continuous_pi fun i : Fin n => Units.continuous_coe_inv.comp
        (continuous_apply i : Continuous (fun d : Fin n → Sˣ => d i))).matrix_diagonal

omit [TopologicalSpace S] in
private theorem diagonalUnits_isDiag (d : Fin n → Sˣ) :
    Matrix.IsDiag (splitDiagonalUnits d).val := by
  intro i j hij
  rw [splitDiagonalUnits_val]
  exact Matrix.diagonal_apply_ne _ hij

private def torusDiagonalUnit (t : C.T) (i : Fin n) : Sˣ := by
  let a := (P.groupEquiv t.val).1
  have hd : Matrix.IsDiag a.val := (P.mem_T_iff _).mp t.property
  have hm := congrArg (fun x : Matrix (Fin n) (Fin n) S => x i i) a.val_inv
  change (a.val * a.inv) i i = (1 : Matrix (Fin n) (Fin n) S) i i at hm
  rw [← hd.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_eq] at hm
  exact ⟨a.val i i, a.inv i i, hm, (mul_comm _ _).trans hm⟩

private theorem diagonalUnits_torusDiagonalUnit (t : C.T) :
    splitDiagonalUnits (P.torusDiagonalUnit t) = (P.groupEquiv t.val).1 := by
  apply Units.ext
  rw [splitDiagonalUnits_val]
  exact ((P.mem_T_iff _).mp t.property).diagonal_diag

/-- In the split group the torus consists of a tuple of diagonal units and the multiplier. -/
def torusEquiv : C.T ≃ₜ* (Fin n → Sˣ) × Sˣ := by
  let e := P.groupEquiv
  let f (t : C.T) := (P.torusDiagonalUnit t, (e t.val).2)
  let g (p : (Fin n → Sˣ) × Sˣ) : C.T :=
    ⟨e.symm (splitDiagonalUnits p.1, p.2), (P.mem_T_iff _).mpr (by
      change Matrix.IsDiag (e (e.symm (splitDiagonalUnits p.1, p.2))).1.val
      rw [e.apply_symm_apply]
      exact diagonalUnits_isDiag p.1)⟩
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    change e.symm (splitDiagonalUnits (P.torusDiagonalUnit t), (e t.val).2) = t.val
    rw [P.diagonalUnits_torusDiagonalUnit]
    exact e.symm_apply_apply _
  · intro p
    have he := e.apply_symm_apply (splitDiagonalUnits p.1, p.2)
    apply Prod.ext
    · refine funext fun i => Units.ext ?_
      change (e (g p).val).1 i i = (p.1 i).val
      rw [show e (g p).val = _ from he]
      change (splitDiagonalUnits p.1).val i i = _
      rw [splitDiagonalUnits_val]
      exact Matrix.diagonal_apply_eq _ _
    · change (e (g p).val).2 = p.2
      exact congrArg Prod.snd he
  · intro t s
    refine Prod.ext (funext fun i => Units.ext ?_) ?_
    · have h := (P.mem_T_iff _).mp t.property
      change (e (t.val * s.val)).1 i i = (e t.val).1 i i * (e s.val).1 i i
      rw [map_mul]
      change ((e t.val).1.val * (e s.val).1.val) i i = _
      nth_rw 1 [← h.diagonal_diag]
      rw [Matrix.diagonal_mul]
      rfl
    · change (e (t.val * s.val)).2 = (e t.val).2 * (e s.val).2
      rw [map_mul]
      rfl
  · have hfirst : Continuous (fun t : C.T => (e t.val).1) :=
      continuous_fst.comp (e.continuous.comp continuous_subtype_val)
    refine (continuous_pi fun i => Units.continuous_iff.mpr ⟨?_, ?_⟩).prodMk
      (continuous_snd.comp (e.continuous.comp continuous_subtype_val))
    · exact (continuous_apply_apply i i).comp
        ((show Continuous (fun a : GeneralLinear n S => a.val) from Units.continuous_val).comp
          hfirst)
    · exact (continuous_apply_apply i i).comp
        ((show Continuous (fun a : GeneralLinear n S => (a⁻¹).val) from
          Units.continuous_coe_inv).comp hfirst)
  · exact (e.symm.continuous.comp
      ((continuous_splitDiagonalUnits.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

@[simp] theorem torusEquiv_fst_val (t : C.T) (i : Fin n) :
    ((P.torusEquiv t).1 i).val = (P.groupEquiv t.val).1 i i := rfl

@[simp] theorem torusEquiv_snd (t : C.T) : (P.torusEquiv t).2 = C.multiplier t.val := rfl

theorem groupEquiv_torusEquiv (t : C.T) :
    P.groupEquiv t.val =
      ((BlockShape.singletons n).leviEmbedding S
        (BlockShape.singletonLevi S (P.torusEquiv t).1), (P.torusEquiv t).2) :=
  Prod.ext (P.diagonalUnits_torusDiagonalUnit t).symm rfl

theorem torusEquiv_mem_level_iff [NeZero n] [IsTopologicalRing S] [T2Space S]
    (O : Subring S) (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O) (t : C.T) :
    t ∈ C.torusLevel.subgroup ↔
      (∀ i, (P.torusEquiv t).1 i ∈ O.toSubmonoid.units) ∧ (P.torusEquiv t).2 ∈ O.toSubmonoid.units := by
  change t.val ∈ C.K.subgroup ↔ _
  rw [P.mem_K_iff O hO, P.groupEquiv_torusEquiv]
  refine and_congr ?_ Iff.rfl
  simp only [GeneralLinearGroup.mem_integralSubgroup, Submonoid.mem_units_iff]
  change ((∀ i j, (splitDiagonalUnits (P.torusEquiv t).1).val i j ∈ O) ∧
      (∀ i j, ((splitDiagonalUnits (P.torusEquiv t).1)⁻¹).val i j ∈ O)) ↔ _
  rw [splitDiagonalUnits_val, splitDiagonalUnits_inv]
  let a := (P.torusEquiv t).1
  change ((∀ i j, Matrix.diagonal (fun i => (a i).val) i j ∈ O) ∧
      (∀ i j, Matrix.diagonal (fun i => ((a i)⁻¹).val) i j ∈ O)) ↔
    ∀ i, (a i).val ∈ O ∧ ((a i)⁻¹).val ∈ O
  constructor
  · intro h i
    exact ⟨by simpa only [Matrix.diagonal_apply_eq] using h.1 i i,
      by simpa only [Matrix.diagonal_apply_eq] using h.2 i i⟩
  · intro h
    constructor <;> intro i j <;> by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using (h i).1
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact O.zero_mem
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using (h i).2
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact O.zero_mem

end Langlands.BaseChange.Unitary.SimilitudeModel.SplitCoefficients
