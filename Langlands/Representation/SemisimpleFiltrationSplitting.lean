import Langlands.Algebra.CanonicalReynolds
import Langlands.Algebra.EnvelopingModuleGradedEquivariance
import Mathlib.LinearAlgebra.Projection

/-! # Splitting an exhaustive filtration of a semisimple representation -/

open Function Langlands.Algebra.CanonicalReynolds
open scoped DirectSum

set_option autoImplicit false

namespace Langlands.Algebra.FilteredModule

variable {k K V : Type*} [Field k] [Group K] [AddCommGroup V] [Module k V]

variable (F : ℕ → Submodule k V) (σ : Representation k K V)
  (hF : ∀ g n v, v ∈ F n → σ g v ∈ F n)

/-- An increasing exhaustive invariant filtration of a semisimple representation
splits equivariantly as the direct sum of its consecutive quotients. -/
noncomputable def gradedEquiv [σ.IsSemisimpleRepresentation] (hmono : Monotone F)
    (hexhaust : ∀ v, ∃ n, v ∈ F n) : σ.Equiv (gradedRepresentation F σ hF) := by
  have hprev (n : ℕ) : previous F n ≤ F n := by
    cases n with
    | zero => exact bot_le
    | succ n => exact hmono (Nat.le_succ n)
  have hstable (n : ℕ) : IsStable σ (previous F n) := by
    intro g v hv
    cases n with
    | zero =>
      have hv0 : v = 0 := by simpa [previous] using hv
      simp [previous, hv0]
    | succ n => exact hF g n v hv
  choose Q hQ hcompl using fun n ↦ exists_isStable_isCompl (hstable n)
  let D (n : ℕ) := Q n ⊓ F n
  have hD (n : ℕ) : IsStable σ (D n) := fun g v hv ↦
    ⟨hQ n g v hv.1, hF g n v hv.2⟩
  have hsup (n : ℕ) : previous F n ⊔ D n = F n := by
    change previous F n ⊔ Q n ⊓ F n = F n
    rw [← sup_inf_assoc_of_le (Q n) (hprev n), (hcompl n).sup_eq_top, top_inf_eq]
  have hprefix (n : ℕ) : (Finset.range n).sup D = previous F n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert, ih, sup_comm, hsup]
      rfl
  have hindep : iSupIndep D := by
    have hfin (n : ℕ) : (Finset.range n).SupIndep D := by
      induction n with
      | zero => exact Finset.supIndep_empty D
      | succ n ih =>
        rw [Finset.range_add_one]
        apply ih.insert
        rw [hprefix]
        exact (hcompl n).disjoint.symm.mono_left inf_le_left
    rw [iSupIndep_iff_supIndep]
    intro s
    apply (hfin (s.sup id + 1)).subset
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hiSup : iSup D = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨n, hv⟩ := hexhaust v
    have hn : F n ≤ iSup D := by
      change previous F (n + 1) ≤ iSup D
      rw [← hprefix]
      exact Finset.sup_le fun i _ ↦ le_iSup D i
    exact hn hv
  let eV := LinearEquiv.ofBijective (DirectSum.coeLinearMap D)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hiSup)
  let eQ (n : ℕ) : Piece F n ≃ₗ[k] D n :=
    let c := Submodule.isCompl_comap_subtype_of_isCompl_of_le (hcompl n) (hprev n)
    let c' : IsCompl ((previous F n).comap (F n).subtype) ((D n).comap (F n).subtype) := by
      have heq : (D n).comap (F n).subtype = (Q n).comap (F n).subtype := by
        ext v
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, v.property⟩⟩
      rwa [heq]
    ((previous F n).comap (F n).subtype).quotientEquivOfIsCompl _ c' |>.trans
      (Submodule.comapSubtypeEquivOfLe (p := D n) (q := F n) inf_le_right)
  let e := eV.symm.trans (DirectSum.congrLinearEquiv fun n ↦ (eQ n).symm)
  have e_apply (n : ℕ) (v : D n) : e v =
      of F n ⟨v.val, v.property.2⟩ := by
    have hev : eV (DirectSum.lof k ℕ (fun n ↦ D n) n v) = v :=
      DirectSum.coeLinearMap_lof D n v
    change DirectSum.congrLinearEquiv (fun n ↦ (eQ n).symm) (eV.symm v) = _
    have hv : eV.symm v = DirectSum.lof k ℕ (fun n ↦ D n) n v := by
      conv_lhs => rw [← hev, LinearEquiv.symm_apply_apply]
    rw [hv, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
    rfl
  refine Representation.Equiv.mk e fun g ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨u, rfl⟩ := eV.surjective v
  induction u using DirectSum.induction_on with
  | zero => simp
  | of n v =>
    change e (σ g (eV (DirectSum.lof k ℕ (fun n ↦ D n) n v))) =
      gradedRepresentation F σ hF g (e (eV (DirectSum.lof k ℕ (fun n ↦ D n) n v)))
    have hv : eV (DirectSum.lof k ℕ (fun n ↦ D n) n v) = v :=
      DirectSum.coeLinearMap_lof D n v
    let w : D n := ⟨σ g v, hD n g v v.property⟩
    rw [hv, e_apply n v, gradedRepresentation_of]
    exact e_apply n w
  | add u w hu hw =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, hu, hw]

end Langlands.Algebra.FilteredModule
