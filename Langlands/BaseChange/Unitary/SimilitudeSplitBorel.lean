import Langlands.BaseChange.Unitary.SimilitudeSplitLevel
import Langlands.BaseChange.Unitary.SimilitudeSatake
import Langlands.Group.GL.UpperBruhatCells

/-! # The standard Borel in split similitude coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel.SplitCoefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}
  (P : C.SplitCoefficients)

theorem ringEquiv_linearMatrix_apply (g : C.G) (i j : Fin n) :
    P.ringEquiv (C.linearMatrix g i j) =
      ((P.groupEquiv g).1 i j,
        (C.multiplier g).val * ((P.groupEquiv g).1⁻¹ : GeneralLinear n S) j.rev i.rev) :=
  Prod.ext rfl (P.matrixEquiv_snd_apply_group g i j)

theorem mem_B_iff (g : C.G) :
    g ∈ C.B ↔ (P.groupEquiv g).1 ∈ GeneralLinear.upperTriangularSubgroup n S := by
  change C.linearMatrix g ∈ GeneralLinear.upperTriangularSubgroup n C.M ↔ _
  simp only [GeneralLinear.mem_upperTriangularSubgroup_iff]
  constructor
  · intro hg i j hij
    have h := congrArg (fun x : C.M => (P.ringEquiv x).1) (hg i j hij)
    rw [map_zero, Prod.fst_zero] at h
    exact h
  · intro hg i j hij
    have hgi := (GeneralLinear.upperTriangularSubgroup n S).inv_mem
      ((GeneralLinear.mem_upperTriangularSubgroup_iff _).mpr hg)
    apply P.ringEquiv.injective
    rw [P.ringEquiv_linearMatrix_apply, map_zero, hg i j hij,
      (GeneralLinear.mem_upperTriangularSubgroup_iff _).mp hgi _ _ (Fin.rev_lt_rev.mpr hij)]
    simp

omit [TopologicalSpace S] in
private theorem inverse_isDiag (a : GeneralLinear n S) (ha : Matrix.IsDiag a.val) :
    Matrix.IsDiag a⁻¹.val := by
  intro i j hij
  have hleft := congrArg (fun A : Matrix (Fin n) (Fin n) S => A i i) a.inv_val
  have hoff := congrArg (fun A : Matrix (Fin n) (Fin n) S => A i j) a.val_inv
  change (a.inv * a.val) i i = _ at hleft
  change (a.val * a.inv) i j = _ at hoff
  rw [← ha.diagonal_diag, Matrix.mul_diagonal, Matrix.one_apply_eq] at hleft
  rw [← ha.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_ne hij] at hoff
  change a.inv i i * a.val i i = 1 at hleft
  change a.val i i * a.inv i j = 0 at hoff
  calc
    a.inv i j = (a.inv i i * a.val i i) * a.inv i j := by rw [hleft, one_mul]
    _ = 0 := by rw [mul_assoc, hoff, mul_zero]

theorem mem_T_iff (g : C.G) :
    g ∈ C.T ↔ Matrix.IsDiag (P.groupEquiv g).1.val := by
  rw [C.mem_T_iff]
  constructor
  · intro hg i j hij
    have h := congrArg (fun x : C.M => (P.ringEquiv x).1) (hg hij)
    rw [map_zero, Prod.fst_zero] at h
    exact h
  · intro hg i j hij
    apply P.ringEquiv.injective
    rw [P.ringEquiv_linearMatrix_apply, map_zero, hg hij,
      inverse_isDiag _ hg (fun h => hij (Fin.rev_injective h).symm)]
    simp

theorem mem_N_iff [NeZero n] (g : C.G) :
    g ∈ C.N ↔ (P.groupEquiv g).1 ∈ GeneralLinear.upperUnipotent n S ∧
      C.multiplier g = 1 := by
  let a := (P.groupEquiv g).1
  have hB : C.linearMatrix g ∈ GeneralLinear.upperTriangularSubgroup n C.M ↔
      a ∈ GeneralLinear.upperTriangularSubgroup n S := P.mem_B_iff g
  change C.linearMatrix g ∈ GeneralLinear.upperUnipotent n C.M ↔ _
  simp only [GeneralLinear.mem_upperUnipotent_iff, ← GeneralLinear.mem_upperTriangularSubgroup_iff,
    hB]
  constructor
  · rintro ⟨hb, hd⟩
    have hdiag (i : Fin n) : a i i = 1 := by
      have h := congrArg Prod.fst (P.ringEquiv_linearMatrix_apply g i i)
      rw [hd, map_one] at h
      exact h.symm
    have ha : a ∈ GeneralLinear.upperUnipotent n S :=
      (GeneralLinear.mem_upperUnipotent_iff n S a).mpr
        ⟨(GeneralLinear.mem_upperTriangularSubgroup_iff _).mp hb, hdiag⟩
    have hai := (GeneralLinear.mem_upperUnipotent_iff n S a⁻¹).mp
      ((GeneralLinear.upperUnipotent n S).inv_mem ha)
    refine ⟨⟨hb, hdiag⟩, Units.ext ?_⟩
    have h := congrArg Prod.snd (P.ringEquiv_linearMatrix_apply g 0 0)
    rw [hd, map_one] at h
    change (1 : S) = (C.multiplier g).val * a⁻¹ (0 : Fin n).rev (0 : Fin n).rev at h
    rw [hai.2, mul_one] at h
    exact h.symm
  · rintro ⟨⟨hb, hd⟩, hs⟩
    have ha : a ∈ GeneralLinear.upperUnipotent n S :=
      (GeneralLinear.mem_upperUnipotent_iff n S a).mpr
        ⟨(GeneralLinear.mem_upperTriangularSubgroup_iff _).mp hb, hd⟩
    have hai := (GeneralLinear.mem_upperUnipotent_iff n S a⁻¹).mp
      ((GeneralLinear.upperUnipotent n S).inv_mem ha)
    refine ⟨hb, fun i => P.ringEquiv.injective ?_⟩
    rw [P.ringEquiv_linearMatrix_apply, map_one]
    change (a i i, (C.multiplier g).val * a⁻¹ i.rev i.rev) = (1, 1)
    rw [hd, hai.2, hs, Units.val_one, mul_one]

/-- The radical in split coordinates is the general linear upper unipotent subgroup. -/
def radicalEquiv [NeZero n] : C.N ≃ₜ* GeneralLinear.upperUnipotent n S := by
  let e := P.groupEquiv
  let f (u : C.N) : GeneralLinear.upperUnipotent n S :=
    ⟨(e u.val).1, ((P.mem_N_iff u.val).mp u.property).1⟩
  let g (u : GeneralLinear.upperUnipotent n S) : C.N :=
    ⟨e.symm (u.val, 1), (P.mem_N_iff _).mpr
      (by change (e (e.symm (u.val, 1))).1 ∈ _ ∧ (e (e.symm (u.val, 1))).2 = _
          rw [e.apply_symm_apply]
          exact ⟨u.property, rfl⟩)⟩
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    apply e.injective
    change e (e.symm ((e u.val).1, 1)) = e u.val
    rw [e.apply_symm_apply]
    exact Prod.ext rfl (((P.mem_N_iff u.val).mp u.property).2.symm)
  · intro u
    apply Subtype.ext
    exact congrArg Prod.fst (e.apply_symm_apply (u.val, 1))
  · intro u v
    apply Subtype.ext
    exact congrArg Prod.fst (e.map_mul u.val v.val)
  · exact (continuous_fst.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
  · exact (e.symm.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

@[simp] theorem radicalEquiv_val [NeZero n] (u : C.N) :
    (P.radicalEquiv u).val = (P.groupEquiv u.val).1 := rfl

end SimilitudeModel.SplitCoefficients
end Langlands.BaseChange.Unitary
