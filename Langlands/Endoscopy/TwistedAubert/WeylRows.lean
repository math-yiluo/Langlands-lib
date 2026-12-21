import Langlands.Representation.Geometric.WeylBlockLabels
import Langlands.Representation.Geometric.TypeASolomonCoefficientProof

/-! # Weyl double cosets carrying whole columns to rows -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Finset

variable {n : ℕ} (B C : BlockShape n)

/-- Minimal representatives whose source Weyl subgroup survives the intersection. -/
abbrev WholeCell := {w : MinimalRepresentatives B C //
  blockWeyl B ⊓ (blockWeyl C).comap (MulAut.conj w.val).toMonoidHom = blockWeyl B}

/-- One target row per source column with prescribed row sums. -/
def RowAssignment := {f : Fin B.length → Fin C.length //
  ∀ j, (∑ i, if f i = j then B.size i else 0) = C.size j}

namespace RowAssignment

instance : Fintype (RowAssignment B C) := by unfold RowAssignment; infer_instance

private theorem count (f : Fin B.length → Fin C.length) (j : Fin C.length) :
    (univ.filter fun a => f (blockIndex B a) = j).card =
      ∑ i, if f i = j then B.size i else 0 := by
  rw [card_filter, ← Equiv.sum_comp B.indexEquiv, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  change (∑ a : Fin (B.size i), if f (blockIndex B (B.index i a)) = j then 1 else 0) = _
  by_cases h : f i = j <;> simp [h]

private theorem count_perm (w : Equiv.Perm (Fin n)) (j : Fin C.length) :
    (univ.filter fun a => blockIndex C (w a) = j).card = C.size j := by
  rw [card_filter, Equiv.sum_comp w (fun a => if blockIndex C a = j then 1 else (0 : ℕ)),
    ← card_filter]
  simpa using count C C id j

variable {B C}

theorem admissible (x : RowAssignment B C) :
    IsAdmissibleBlockLabeling B C (fun a => x.val (blockIndex B a)) := by
  refine ⟨fun i a b _ => ?_,fun j => (count B C x.val j).trans (x.property j)⟩
  simp

def cell (x : RowAssignment B C) : WholeCell B C := by
  let w := x.admissible.existsUnique_minimalRepresentative.choose
  have hw := x.admissible.existsUnique_minimalRepresentative.choose_spec.1
  refine ⟨⟨w,hw.1⟩,(TypeASolomon.intersection_eq_iff B C B w).mpr ?_⟩
  intro a b
  exact ⟨fun h => ⟨h,(hw.2 a).trans ((congrArg x.val h).trans (hw.2 b).symm)⟩,And.left⟩

theorem cell_label (x : RowAssignment B C) (a : Fin n) :
    blockIndex C (x.cell.val.val a) = x.val (blockIndex B a) :=
  x.admissible.existsUnique_minimalRepresentative.choose_spec.1.2 a

theorem cell_bijective : Function.Bijective (cell (B := B) (C := C)) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    let a := B.index i ⟨0,B.positive i⟩
    have he := x.cell_label a
    rw [h, y.cell_label] at he
    simpa [a] using he.symm
  · intro w
    let f (i : Fin B.length) := blockIndex C (w.val.val (B.index i ⟨0,B.positive i⟩))
    have hf (a : Fin n) : blockIndex C (w.val.val a) = f (blockIndex B a) :=
      (((TypeASolomon.intersection_eq_iff B C B w.val.val).mp w.property a
        (B.index (blockIndex B a) ⟨0,B.positive _⟩)).mp (blockIndex_index _ _ _).symm).2
    have hs (j : Fin C.length) : (∑ i, if f i = j then B.size i else 0) = C.size j := by
      rw [← count B C f j, ← count_perm C w.val.val j]
      simp only [hf]
    let x : RowAssignment B C := ⟨f,hs⟩
    exact ⟨x,Subtype.ext (Subtype.ext (eq_of_block_labels x.cell.val.property w.val.property
      fun a => (x.cell_label a).trans (hf a).symm))⟩

def cells (B C : BlockShape n) : RowAssignment B C ≃ WholeCell B C :=
  Equiv.ofBijective _ cell_bijective

theorem coset_eq_iff (x : RowAssignment B C) (w : Equiv.Perm (Fin n)) :
    weylDoubleCoset B C x.cell.val = DoubleCoset.mk (blockWeyl C) (blockWeyl B) w ↔
      ∀ a, blockIndex C (w a) = x.val (blockIndex B a) := by
  rw [weylDoubleCoset, DoubleCoset.eq]
  constructor
  · rintro ⟨c,hc,b,hb,rfl⟩ a
    exact (hc _).trans ((x.cell_label _).trans (congrArg x.val (hb a)))
  · intro h
    refine ⟨w * x.cell.val.val⁻¹,?_,1,(blockWeyl B).one_mem,by group⟩
    intro a
    obtain ⟨a,rfl⟩ := x.cell.val.val.surjective a
    simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply,h,x.cell_label]

/-- The effect on whole columns of multiplying a representative on each side
by a permutation normalizing the respective block system. -/
theorem transport_iff (x y : RowAssignment B C)
    (u v : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length))
    (hu : ∀ a, blockIndex B (u a) = σ (blockIndex B a))
    (hv : ∀ a, blockIndex C (v a) = τ (blockIndex C a)) :
    weylDoubleCoset B C y.cell.val =
      DoubleCoset.mk (blockWeyl C) (blockWeyl B) (v * x.cell.val.val * u⁻¹) ↔
    ∀ i, y.val (σ i) = τ (x.val i) := by
  rw [coset_eq_iff]
  constructor
  · intro h i
    have hi := h (u (B.index i ⟨0,B.positive i⟩))
    simpa only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply,hv,x.cell_label,
      hu,blockIndex_index] using hi.symm
  · intro h a
    obtain ⟨a,rfl⟩ := u.surjective a
    simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply,hv,x.cell_label,hu,h]

/-- Equivariance of the column assignment characterizes the fixed cosets. -/
def fixedCells (u v : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length))
    (hu : ∀ a, blockIndex B (u a) = σ (blockIndex B a))
    (hv : ∀ a, blockIndex C (v a) = τ (blockIndex C a)) :
    {x : RowAssignment B C // ∀ i, x.val (σ i) = τ (x.val i)} ≃
    {w : WholeCell B C // weylDoubleCoset B C w.val =
      DoubleCoset.mk (blockWeyl C) (blockWeyl B) (v * w.val.val * u⁻¹)} :=
  (cells B C).subtypeEquiv fun x => (x.transport_iff x u v σ τ hu hv).symm

end RowAssignment
end Langlands.Endoscopy.TwistedAubert
