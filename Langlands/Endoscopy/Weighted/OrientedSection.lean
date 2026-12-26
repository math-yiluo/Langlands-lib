import Langlands.Endoscopy.Weighted.SectionRestriction
import Langlands.Endoscopy.Weighted.RootOrientation

/-! # Restricting normalizer sections along maps of oriented roots -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootOrientation
open Principal

variable {Λ H I B : Type*} [Group Λ] [Group H]
  (r : RootOrientation Λ I) (o : RootOrientation H B) (pull : Λ →* H)

/-- The action of the common group on all roots is compatible with the
projection, and the positive halves agree under inverse image. -/
structure Projection where
  index : B → I
  positive : ∀ b, b ∈ o.pos ↔ index b ∈ r.pos
  equiv : ∀ h b, index (o.act (pull h) b) = r.act h (index b)

namespace Projection
variable {r o pull} (p : r.Projection o pull)

def positiveIndex (b : o.pos) : r.pos := ⟨p.index b.val, (p.positive b.val).mp b.property⟩

theorem signs (h : Λ) (b : o.pos) :
    o.signs.neg (pull h) b = r.signs.neg h (p.positiveIndex b) := by
  apply Bool.eq_iff_iff.mpr
  rw [o.neg,r.neg,← map_inv,p.positive,p.equiv]
  rfl

variable [Fintype B] {T : Type*} [CommGroup T]

/-- A fibre over a positive root can be computed before passing to the
positive subtype. -/
theorem prod_positiveIndex (t : B → T) (i : r.pos) :
    (∏ b : o.pos with p.positiveIndex b = i, t b.val) = ∏ b with p.index b = i.val, t b := by
  refine Finset.prod_bij (fun b _ => b.val) ?_ ?_ ?_ (by intros; rfl)
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hb).2⟩
  · intro b _ c _ h
    exact Subtype.ext h
  · intro b hb
    have e := (Finset.mem_filter.mp hb).2
    have hp : b ∈ o.pos := (p.positive b).mpr (e.symm ▸ i.property)
    exact ⟨⟨b,hp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext e⟩,rfl⟩

variable {G J : Type*} [Group G] [Group J] [MulDistribMulAction H G] [MulDistribMulAction Λ J]
  {t : B → T} {j : T →* G} {word : H → G}
  (d : o.signs.Section (fun b => t b.val) j word)
  (m : G →* J) (hm : ∀ h x, m (pull h • x) = h • m x)
  {n : Λ → J} (hn : ∀ h, m (word (pull h)) = n h)

/-- Pull an absolute section to the common group, keeping its original
torus for the label calculation. -/
def restriction : r.signs.Restriction n where
  H := H
  G := G
  T := T
  R := o.pos
  abs := o.signs
  torus := j
  label b := t b.val
  word := word
  sectionLaw := d
  pull := pull
  map := m
  equiv := hm
  agrees := hn
  index := p.positiveIndex
  signs := p.signs

variable {M : Type*} [CommGroup M] (k : M →* J) (a : r.pos → M)

theorem labels_iff : (p.restriction d m hm hn).Labels k a ↔
    ∀ i : r.pos, m (j (∏ b with p.index b = i.val, t b)) = k (a i) := by
  unfold RootSigns.Restriction.Labels RootSigns.Restriction.fibre
  simp only [restriction]
  apply forall_congr'
  intro i
  rw [← p.prod_positiveIndex]
  apply iff_of_eq
  apply congrArg (fun s : Finset o.pos => m (j (∏ b ∈ s, t b.val)) = k (a i))
  congr 1

end Projection
end Langlands.Endoscopy.Weighted.RootOrientation
