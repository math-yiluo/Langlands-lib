import Langlands.Endoscopy.Classification.LocalReferenceImage

/-! # Extension from a single elliptic coordinate -/

noncomputable section
namespace Langlands.Endoscopy
open scoped Classical
universe b c d

namespace SimultaneousTransfer
variable {D : Diagram.{b,c,d}}

namespace Diagram

/-- The conditions at a single top coordinate, using the same value for
all occurrences of a given proper pair. Other coordinates are unrestricted. -/
structure CompatibleAt (e : D.E) (y : D.Extended) : Prop where
  top : y (D.top e) ∈ D.fixed (D.top e)
  fixed : ∀ r, y (D.pair e r) ∈ D.fixed (D.pair e r)
  relevant : ∀ r, D.restrict e r (y (D.top e)) = y (D.pair e r)
  irrelevant : ∀ r, D.auxRestrict e r (y (D.top e)) = 0

theorem CompatibleAt.sub {e : D.E} {y z : D.Extended} (h : CompatibleAt e y)
    (hz : z ∈ D.simultaneous) : CompatibleAt e (y - z) where
  top := (D.fixed _).sub_mem h.top (hz.1 _)
  fixed r := (D.fixed _).sub_mem (h.fixed r) (hz.1 _)
  relevant r := by rw [Pi.sub_apply, map_sub, h.relevant, hz.2.1, Pi.sub_apply]
  irrelevant r := by rw [Pi.sub_apply, map_sub, h.irrelevant, hz.2.2, sub_zero]

end Diagram

namespace Layers

variable (L : Layers D) (e : D.E)

def belowAt (n : ℕ) (y : D.Extended) : Prop :=
  ∀ r p, L.label (D.pair e r) = some p → n ≤ L.degree p → y (D.pair e r) = 0

/-- A leading nonvanishing restriction of a single compatible coordinate
is stably cuspidal on the associated proper pair. -/
def LeadingAt : Prop :=
  ∀ n y, D.CompatibleAt e y → L.belowAt e (n+1) y →
    ∀ r p, L.label (D.pair e r) = some p → L.degree p = n →
      y (D.pair e r) ∈ L.stableCusp (D.pair e r)

variable {L e}

theorem extend_cuspidal_at {y : D.Extended} (hy : D.CompatibleAt e y)
    (hb : L.belowAt e 0 y) :
    ∃ z ∈ D.simultaneous, z (D.top e) = y (D.top e) := by
  let z : D.Extended := fun i => if i = D.top e then y i else 0
  have top : z (D.top e) = y (D.top e) := ite_eq_left rfl
  have other {k : D.E} (h : k ≠ e) : z (D.top k) = 0 :=
    ite_eq_right (fun eq => h (D.top.injective eq))
  have proper (k : D.E) (r : D.Relevant k) : z (D.pair k r) = 0 :=
    ite_eq_right (fun eq => L.proper k r ((L.top_iff _).mpr ⟨e,eq.symm⟩))
  refine ⟨z, ⟨?_,?_,?_⟩, top⟩
  · intro i
    by_cases h : i = D.top e
    · subst i
      rw [top]
      exact hy.top
    · rw [show z i = 0 from ite_eq_right h]
      exact (D.fixed i).zero_mem
  · intro k r
    rw [proper]
    by_cases h : k = e
    · subst k
      rw [top, hy.relevant]
      obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (L.proper e r)
      exact hb r p hp (Nat.zero_le _)
    · rw [other h, map_zero]
  · intro k r
    by_cases h : k = e
    · subst k
      rw [top, hy.irrelevant]
    · rw [other h, map_zero]

variable {T : D.source.Q →ₗ[ℂ] D.Elliptic} {U : D.source.Q →ₗ[ℂ] D.Extended}
    (hs : L.SourceGrading) (hl : L.ProperLifting) (hc : L.Comparison T U)
    (ht : L.LeadingAt e)
include hs hl hc ht

/-- Fill only the slots incident to the chosen datum. All other slots
of this degree can be prescribed to be zero. -/
theorem exists_sub_belowAt (n : ℕ) {y : D.Extended} (hy : D.CompatibleAt e y)
    (hb : L.belowAt e (n+1) y) :
    ∃ x, L.belowAt e n (y - U x) := by
  let v : D.Extended := fun i => if ∃ r, D.pair e r = i then y i else 0
  have mem (p : L.AtDegree n) (i : L.Fiber p.val) :
      v i.val ∈ L.stableCusp i.val ⊓ D.fixed i.val := by
    obtain ⟨i,hi⟩ := i
    change v i ∈ L.stableCusp i ⊓ D.fixed i
    dsimp only [v]
    split
    · next h =>
        obtain ⟨r,rfl⟩ := h
        exact ⟨ht n y hy hb r p.val hi p.property.2,hy.fixed r⟩
    · exact Submodule.zero_mem _
  choose a ha using fun p : L.AtDegree n =>
    hl p.val p.property.1 (fun i => v i.val) (mem p)
  obtain ⟨x,hx,hxa⟩ := hs.lift n a
  refine ⟨x,fun r p hp hn => ?_⟩
  rw [Pi.sub_apply, hc.levi x p _ hp, sub_eq_zero]
  rcases Nat.lt_or_eq_of_le hn with hn | hn
  · rw [hx p hn, map_zero]
    exact hb r p hp hn
  · let k : L.AtDegree n := ⟨p,L.representative p _ hp,hn.symm⟩
    rw [show D.constant p x = (a k).val from hxa k]
    exact (show v (D.pair e r) = y (D.pair e r) from ite_eq_left ⟨r,rfl⟩).symm.trans
      (ha k ⟨_,hp⟩).symm

theorem extend_belowAt (n : ℕ) {y : D.Extended} (hy : D.CompatibleAt e y)
    (hb : L.belowAt e n y) : ∃ z ∈ D.simultaneous, z (D.top e) = y (D.top e) := by
  induction n generalizing y with
  | zero => exact extend_cuspidal_at hy hb
  | succ n ih =>
    obtain ⟨x,hx⟩ := exists_sub_belowAt hs hl hc ht n hy hb
    obtain ⟨z,hz,he⟩ := ih (hy.sub (hc.mem_simultaneous x)) hx
    exact ⟨z + U x,D.simultaneous.add_mem hz (hc.mem_simultaneous x),by
      rw [Pi.add_apply, he, Pi.sub_apply, sub_add_cancel]⟩

theorem extend_at {y : D.Extended} (hy : D.CompatibleAt e y) :
    ∃ z ∈ D.simultaneous, z (D.top e) = y (D.top e) := by
  obtain ⟨N,hN⟩ := L.bounded
  exact extend_belowAt hs hl hc ht N hy fun _ p _ h => (not_le.mpr (hN p) h).elim

end Layers
end SimultaneousTransfer

namespace Classification.PacketTable.TransferCoordinate
open SimultaneousTransfer
variable (A : TransferCoordinate.{b,c,d}) {L : Layers A.F}
    {T : A.F.source.Q →ₗ[ℂ] A.F.Elliptic} {U : A.F.source.Q →ₗ[ℂ] A.F.Extended}

theorem projected_iff_compatible (hs : L.SourceGrading) (hl : L.ProperLifting)
    (hc : L.Comparison T U) (ht : L.LeadingAt A.e) (q : A.stable.Q) :
    q ∈ A.projected ↔
      ∃ y : A.F.Extended, A.F.CompatibleAt A.e y ∧ y (A.F.top A.e) = q := by
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨y.val,⟨y.property.1 _,fun _ => y.property.1 _,y.property.2.1 _,y.property.2.2 _⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := Layers.extend_at hs hl hc ht hy
    exact ⟨_,⟨⟨z,hz⟩,rfl⟩,he⟩

/-- The tests of one class, with no choices at other elliptic data.
Equal labels have the same quotient after transport. -/
structure Conditions (q : A.stable.Q) : Prop where
  top : q ∈ A.F.fixed (A.F.top A.e)
  fixed : ∀ r, A.F.restrict A.e r q ∈ A.F.fixed (A.F.pair A.e r)
  consistent : ∀ r s, A.F.pair A.e r = A.F.pair A.e s →
    HEq (A.F.restrict A.e r q) (A.F.restrict A.e s q)
  irrelevant : ∀ r, A.F.auxRestrict A.e r q = 0

theorem projected_iff_conditions (hs : L.SourceGrading) (hl : L.ProperLifting)
    (hc : L.Comparison T U) (ht : L.LeadingAt A.e) (q : A.stable.Q) :
    q ∈ A.projected ↔ A.Conditions q := by
  rw [A.projected_iff_compatible hs hl hc ht]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨hy.top,fun r => ?_,fun r s h => ?_,hy.irrelevant⟩
    · rw [hy.relevant]
      exact hy.fixed r
    · have dep {i j : A.F.Plus} (e : i = j) : HEq (y i) (y j) := by subst j; rfl
      rw [hy.relevant,hy.relevant]
      exact dep h
  · intro h
    have fills (i : A.F.Plus) : ∃ v : (A.F.stable i).Q,
        (A.F.top A.e = i → HEq v q) ∧
          ∀ r, A.F.pair A.e r = i → HEq v (A.F.restrict A.e r q) := by
      by_cases hi : A.F.top A.e = i
      · subst i
        exact ⟨q,fun _ => HEq.rfl,fun r hr =>
          (L.proper A.e r ((L.top_iff _).mpr ⟨A.e,hr.symm⟩)).elim⟩
      by_cases hi' : ∃ r, A.F.pair A.e r = i
      · obtain ⟨r,rfl⟩ := hi'
        exact ⟨A.F.restrict A.e r q,fun he => (hi he).elim,fun s hs => h.consistent r s hs.symm⟩
      exact ⟨0,fun he => (hi he).elim,fun r hr => (hi' ⟨r,hr⟩).elim⟩
    choose y hy using fills
    have top := eq_of_heq ((hy _).1 rfl)
    have pair (r) := eq_of_heq ((hy _).2 r rfl)
    exact ⟨y,⟨by rw [top]; exact h.top,fun r => by rw [pair]; exact h.fixed r,
      fun r => by rw [top,pair],fun r => by rw [top,h.irrelevant]⟩,top⟩

end Classification.PacketTable.TransferCoordinate
end Langlands.Endoscopy
