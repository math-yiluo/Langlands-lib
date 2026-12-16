import Langlands.Endoscopy.Packet.InductionStatement

/-! # Counting occurrences in disjoint multiplicity-free inductions -/

open scoped Classical
namespace Langlands.Endoscopy.Packet.Induction

universe m g a b l p k

variable {M : Type m} {G : Type g} {A : Type a} {B : Type b}
  [AddCommGroup A] [AddCommGroup B]
  {L : PairedPacket.{m,a,l} M A} {P : PairedPacket.{g,b,p} G B}
  {D : InductionData.{m,g,a,b,l,p,k} L P}

private theorem inducing_eq (hd : D.Disjoint) {s : G} {x y : M}
    (hx : D.Induces x s) (hy : D.Induces y s) : x = y := by
  obtain ⟨hx, r, hr⟩ := hx
  obtain ⟨hy, u, hu⟩ := hy
  exact Classical.byContradiction fun h => hd x hx y hy h r u (hr.trans hu.symm)

/-- Projection to the Levi occurrence is bijective on a constituent fibre. -/
private theorem multiplicity_eq (hm : D.MultiplicityFree) (hd : D.Disjoint)
    {s : G} {x : M} (hx : D.Induces x s) : P.multiplicity s = L.multiplicity x := by
  let J := {j : D.Occ // (D.constituent j).val = s}
  let e : J ≃ P.Fiber s := D.matchOcc.subtypeEquiv fun j => by
    rw [D.preserves]
    rfl
  let project : J → L.Fiber x := fun j =>
    ⟨j.val.1, inducing_eq hd ⟨⟨j.val.1, rfl⟩, j.val.2, j.property⟩ hx⟩
  refine Fintype.card_congr (e.symm.trans (Equiv.ofBijective project ⟨?_, ?_⟩))
  · rintro ⟨⟨i, r⟩, hr⟩ ⟨⟨i', u⟩, hu⟩ h
    have hi : i = i' := congrArg Subtype.val h
    subst i'
    have hru : r = u := hm _ ⟨i, rfl⟩ (hr.trans hu.symm)
    subst u
    rfl
  · rintro ⟨i, hi⟩
    subst x
    obtain ⟨r, hr⟩ := hx.2
    exact ⟨⟨⟨i, r⟩, hr⟩, rfl⟩

private theorem weight_eq (hm : D.MultiplicityFree) (hd : D.Disjoint)
    (c : ∀ x, D.Summand x → ℂ) {x y : M} (hx : x ∈ L.Support) (hy : y ∈ L.Support)
    (r : D.Summand x) (u : D.Summand y) (h : D.label x r = D.label y u) :
    c x r = c y u := by
  have hxy : x = y := inducing_eq hd ⟨hx, r, h⟩ ⟨hy, u, rfl⟩
  subst y
  exact congrArg (c x) (hm x hx h)

/-- Each occurring target class has a unique inducing class, with one copy per
Levi occurrence and a common scalar on all these copies. -/
theorem counting : CountingStatement.{m,g,a,b,l,p,k} := by
  intro M G A B _ _ L P D hm hd
  let rep (s : P.Support) : D.Occ :=
    D.matchOcc.symm (show ∃ i, P.label i = s.val from s.property).choose
  have hrep (s : P.Support) : (D.constituent (rep s)).val = s.val := by
    change D.label _ _ = _
    rw [← D.preserves, show D.matchOcc (rep s) = _ from D.matchOcc.apply_symm_apply _]
    exact (show ∃ i, P.label i = s.val from s.property).choose_spec
  refine ⟨?_, fun _ _ hx => multiplicity_eq hm hd hx, ?_, ?_⟩
  · intro s
    have hx : D.Induces (L.label (rep s).1) s.val :=
      ⟨⟨(rep s).1, rfl⟩, (rep s).2, hrep s⟩
    exact ⟨_, hx, fun _ hy => inducing_eq hd hy hx⟩
  · intro s
    apply Eq.symm
    exact Nat.card_congr (D.matchOcc.subtypeEquiv fun j => by
      rw [show P.toSupport (D.matchOcc j) = D.constituent j from Subtype.ext (D.preserves j)])
  · intro c
    funext j
    let t := rep (D.constituent j)
    exact weight_eq hm hd c ⟨j.1, rfl⟩ ⟨t.1, rfl⟩ j.2 t.2 (hrep (D.constituent j)).symm

end Langlands.Endoscopy.Packet.Induction
