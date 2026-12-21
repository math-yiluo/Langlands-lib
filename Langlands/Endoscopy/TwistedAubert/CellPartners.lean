import Langlands.Endoscopy.TwistedAubert.CutRows
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-! # The involution on all geometric cells for a stable cut -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.ColumnOrbits
open GeneralLinear Geometric Aubert.ActualCutComplex

variable {n r k : ℕ} {B C : BlockShape n} {σ : Equiv.Perm (Fin B.length)}
  {P : PairSizes n r} (L : ColumnOrbits B σ P)

include L in
theorem twice (i : Fin B.length) : σ (σ i) = i := by
  obtain ⟨(⟨a,b⟩|j),rfl⟩ := L.index.surjective i
  · rw [L.pair,L.pair,Bool.not_not]
  · rw [L.fixed,L.fixed]

include L in
theorem size_eq (i : Fin B.length) : B.size i = B.size (σ i) := by
  obtain ⟨(⟨a,b⟩|j),rfl⟩ := L.index.surjective i
  · rw [L.pair,L.size,L.size]
  · rw [L.fixed]

/-- Carry each coordinate to the same position in its partner column. -/
def coordinates : Equiv.Perm (Fin n) :=
  B.indexEquiv.symm.trans ((Equiv.sigmaCongr σ (fun i => finCongr (L.size_eq i))).trans B.indexEquiv)

theorem coordinates_block (a : Fin n) :
    blockIndex B (L.coordinates a) = σ (blockIndex B a) := by
  unfold blockIndex coordinates
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem inverse_block (a : Fin n) :
    blockIndex B (L.coordinates⁻¹ a) = σ (blockIndex B a) := by
  obtain ⟨x,rfl⟩ := L.coordinates.surjective a
  rw [Equiv.Perm.inv_def,Equiv.symm_apply_apply,L.coordinates_block,L.twice]

/-- Take the unique minimal representative after reflection and column change. -/
def reflectCell (w : MinimalRepresentatives B C) : MinimalRepresentatives B C :=
  (Equiv.ofBijective _ (weylDoubleCoset_bijective B C)).symm
    (DoubleCoset.mk (blockWeyl C) (blockWeyl B) (Fin.revPerm * w.val * L.coordinates⁻¹))

theorem reflectCell_coset (w : MinimalRepresentatives B C) :
    weylDoubleCoset B C (L.reflectCell w) = DoubleCoset.mk (blockWeyl C) (blockWeyl B)
      (Fin.revPerm * w.val * L.coordinates⁻¹) :=
  (Equiv.ofBijective _ (weylDoubleCoset_bijective B C)).apply_symm_apply _

theorem reflectCell_twice (h : C.reverse = C) (w : MinimalRepresentatives B C) :
    L.reflectCell (L.reflectCell w) = w := by
  apply weylDoubleCoset_injective
  rw [L.reflectCell_coset]
  obtain ⟨c,hc,b,hb,he⟩ := DoubleCoset.eq.mp (L.reflectCell_coset w).symm
  symm
  apply DoubleCoset.eq.mpr
  refine ⟨Fin.revPerm * c * Fin.revPerm,?_,L.coordinates⁻¹ * b * L.coordinates⁻¹,?_,?_⟩
  · intro a
    change blockIndex C (c a.rev).rev = blockIndex C a
    rw [RowOrbits.block_rev h,hc,RowOrbits.block_rev h,Fin.rev_rev]
  · intro a
    change blockIndex B (L.coordinates⁻¹ (b (L.coordinates⁻¹ a))) = blockIndex B a
    rw [L.inverse_block,hb,L.inverse_block,L.twice]
  · rw [he]
    group

variable {s : Cuts n} (e : Fin k ≃ MinimalRepresentatives B (shape s))

/-- The involution of a geometric filtration in its given order. -/
def partner (hs : reflect s = s) : Equiv.Perm (Fin k) := by
  have he : (shape s).cuts = s := BlockShape.cuts_cutEquiv_symm s
  have h : (shape s).reverse = shape s := RowOrbits.symmetric (by rw [he]; exact hs)
  exact e.trans ((Function.Involutive.toPerm (L.reflectCell (C := shape s))
    (L.reflectCell_twice h)).trans e.symm)

theorem partner_apply (hs : reflect s = s) (i : Fin k) :
    e (L.partner e hs i) = L.reflectCell (e i) :=
  e.apply_symm_apply _

theorem partner_twice (hs : reflect s = s) : Function.Involutive (L.partner e hs) := by
  have he : (shape s).cuts = s := BlockShape.cuts_cutEquiv_symm s
  have h : (shape s).reverse = shape s := RowOrbits.symmetric (by rw [he]; exact hs)
  intro i
  apply e.injective
  rw [L.partner_apply,L.partner_apply,L.reflectCell_twice h]

theorem partner_coset (hs : reflect s = s) (i : Fin k) :
    weylDoubleCoset B (shape s) (e (L.partner e hs i)) =
      DoubleCoset.mk (blockWeyl (shape s)) (blockWeyl B)
        (Fin.revPerm * (e i).val * L.coordinates⁻¹) := by
  rw [L.partner_apply,L.reflectCell_coset]

end Langlands.Endoscopy.TwistedAubert.ColumnOrbits
