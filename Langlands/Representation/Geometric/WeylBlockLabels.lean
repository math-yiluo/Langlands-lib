import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Geometric.WeylUniquenessProof
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-! # Prescribing the destination blocks of a minimal Weyl representative -/

open private minimal_eq_of_block_labels from Langlands.Representation.Geometric.WeylUniquenessProof

namespace Langlands.Geometric

open GeneralLinear (BlockShape)

variable {r : ℕ}

/-- A destination label for each coordinate of the source shape is admissible if the
labels are monotone on each source block and every target block receives its prescribed
number of coordinates. -/
def IsAdmissibleBlockLabeling (B C : BlockShape r) (labels : Fin r → Fin C.length) : Prop :=
  (∀ i, Monotone (fun a : Fin (B.size i) => labels (B.index i a))) ∧
    ∀ j, (Finset.univ.filter (fun a : Fin r => labels a = j)).card = C.size j

/-- A minimal representative is determined by the destination block of every source
coordinate. -/
theorem eq_of_block_labels {B C : BlockShape r} {w v : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative B C w) (hv : IsMinimalRepresentative B C v)
    (h : ∀ a, blockIndex C (w a) = blockIndex C (v a)) : w = v :=
  minimal_eq_of_block_labels B C w v hw hv h

/-- An admissible labeling is realized by a unique minimal representative. The inverse
permutation enumerates each fiber in increasing order inside the corresponding
target block. -/
theorem IsAdmissibleBlockLabeling.existsUnique_minimalRepresentative
    {B C : BlockShape r} {labels : Fin r → Fin C.length}
    (h : IsAdmissibleBlockLabeling B C labels) :
    ∃! w : Equiv.Perm (Fin r), IsMinimalRepresentative B C w ∧
      ∀ a, blockIndex C (w a) = labels a := by
  classical
  let fiber (j : Fin C.length) := Finset.univ.filter (fun a : Fin r => labels a = j)
  let e (j : Fin C.length) : Fin (C.size j) ≃o fiber j :=
    (fiber j).orderIsoOfFin (h.2 j)
  let e' (j : Fin C.length) : Fin (C.size j) ≃ {a : Fin r // labels a = j} :=
    (e j).toEquiv.trans
      { toFun := fun a => ⟨a.val, (Finset.mem_filter.mp a.property).2⟩
        invFun := fun a => ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let v := C.indexEquiv.symm.trans ((Equiv.sigmaCongrRight e').trans (Equiv.sigmaFiberEquiv labels))
  have hv (j : Fin C.length) (a : Fin (C.size j)) : v (C.index j a) = (e j a).val := by
    simp only [v, Equiv.trans_apply]
    rw [show C.index j a = C.indexEquiv ⟨j, a⟩ from rfl, Equiv.symm_apply_apply]
    rfl
  have hvMono (j : Fin C.length) : StrictMono (fun a => v (C.index j a)) := by
    intro a a' hlt
    change v (C.index j a) < v (C.index j a')
    rw [hv, hv]
    exact (e j).strictMono hlt
  have hInvLabel (x : Fin r) : labels (v x) = blockIndex C x := by
    obtain ⟨⟨j, a⟩, rfl⟩ := C.indexEquiv.surjective x
    change labels (v (C.index j a)) = blockIndex C (C.index j a)
    rw [hv, blockIndex_index]
    exact (Finset.mem_filter.mp (e j a).property).2
  let w := v.symm
  have hLabel (a : Fin r) : blockIndex C (w a) = labels a := by
    simpa only [w, Equiv.apply_symm_apply] using (hInvLabel (w a)).symm
  have hw : IsMinimalRepresentative B C w := by
    refine ⟨fun i a a' hlt => ?_, hvMono⟩
    apply lt_of_blockIndex_le C (v := w) hvMono (index_strictMono B i hlt)
    simpa only [hLabel] using (h.1 i) hlt.le
  refine ⟨w, ⟨hw, hLabel⟩, fun w' hw' => ?_⟩
  exact eq_of_block_labels hw'.1 hw (fun a => (hw'.2 a).trans (hLabel a).symm)

end Langlands.Geometric
