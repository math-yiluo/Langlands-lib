import Langlands.Stabilization.Global.SimpleCoordinate

/-! # Lifting a single fixed class through successive proper Levi layers -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global
namespace SimpleRestrictions

universe u v w
variable {D : Diagram.{u,v,w}} {L : Layers D} {e : D.E}
  {T : D.source.Q →ₗ[ℂ] D.Elliptic} {U : D.source.Q →ₗ[ℂ] D.Extended}

private theorem fixedTop (h : L.Comparison T U) (x : D.source.Q) :
    T x e ∈ D.fixed (D.top e) := by
  rw [← h.top x]
  exact h.invariant x _

private theorem bottom (h : SimpleRestrictions L e)
    (ht : D.cuspidalTarget ≤ D.cuspidal.map T) (g : (D.stable (D.top e)).Q)
    (hg : g ∈ D.fixed (D.top e)) (hb : coordinateBelow L e 0 g) : ∃ x, T x e = g := by
  have hc : g ∈ D.stableCuspidal e := by
    constructor
    · refine (Submodule.mem_iInf _).mpr fun s => LinearMap.mem_ker.mpr ?_
      cases he : L.label (D.pair e s) with
      | none => exact (L.proper e s he).elim
      | some p => exact hb s p he (Nat.zero_le _)
    · exact (Submodule.mem_iInf _).mpr fun s => LinearMap.mem_ker.mpr (h.irrelevant g hg s)
  let y : D.Elliptic := Pi.single e g
  have hy : y ∈ D.cuspidalTarget := by
    intro i _
    by_cases he : i = e
    · subst i
      rw [show y e = g by simp [y]]
      exact ⟨hc, hg⟩
    · rw [show y i = 0 by simp [y, he]]
      exact Submodule.zero_mem _
  obtain ⟨x,_,hx⟩ := ht hy
  exact ⟨x, by rw [hx]; simp [y]⟩

/-- Fill the proper pairs outside the coordinate by zero. The agreement
condition makes the prescribed values independent of the occurrence. -/
private theorem leadingValue (h : SimpleRestrictions L e) {n : ℕ}
    (g : (D.stable (D.top e)).Q) (hg : g ∈ D.fixed (D.top e))
    (hb : coordinateBelow L e (n+1) g) (p : L.AtDegree n) (i : L.Fiber p.val) :
    ∃ z ∈ L.stableCusp i.val ⊓ D.fixed i.val,
      ∀ s, D.pair e s = i.val → HEq z (D.restrict e s g) := by
  obtain ⟨i, hi⟩ := i
  by_cases hs : ∃ s, D.pair e s = i
  · obtain ⟨s, rfl⟩ := hs
    exact ⟨_, h.leading n g hg hb s p.val hi p.property.2,
      fun t ht => h.agree g hg s t ht.symm⟩
  · exact ⟨0, Submodule.zero_mem _, fun s he => (hs ⟨s,he⟩).elim⟩

private theorem subtractLayer (h : SimpleRestrictions L e) (hs : L.SourceGrading)
    (hp : L.ProperLifting) (hc : L.Comparison T U) {n : ℕ}
    (g : (D.stable (D.top e)).Q) (hg : g ∈ D.fixed (D.top e))
    (hb : coordinateBelow L e (n+1) g) : ∃ x, coordinateBelow L e n (g - T x e) := by
  choose y hy hys using h.leadingValue g hg hb
  have lift (p : L.AtDegree n) : ∃ a : L.cusp p.val,
      ∀ i : L.Fiber p.val, L.transfer p.val i.val i.property a.val = y p i :=
    hp p.val p.property.1 (y p) (hy p)
  choose a ha using lift
  obtain ⟨x,hx,hxa⟩ := hs.lift n a
  refine ⟨x, fun s p hi hn => ?_⟩
  rw [map_sub, hc.relevant, hc.levi x p _ hi, sub_eq_zero]
  rcases Nat.lt_or_eq_of_le hn with hlt|heq
  · rw [hx p hlt, map_zero]
    exact hb s p hi hlt
  · let q : L.AtDegree n := ⟨p, L.representative p _ hi, heq.symm⟩
    have eq : D.constant p x = (a q).val := hxa q
    rw [eq]
    exact ((ha q ⟨_,hi⟩).trans (eq_of_heq (hys q ⟨_,hi⟩ s rfl))).symm

private theorem liftThrough (h : SimpleRestrictions L e) (hs : L.SourceGrading)
    (hp : L.ProperLifting) (hc : L.Comparison T U)
    (ht : D.cuspidalTarget ≤ D.cuspidal.map T) (n : ℕ)
    (g : (D.stable (D.top e)).Q) (hg : g ∈ D.fixed (D.top e))
    (hb : coordinateBelow L e n g) : ∃ x, T x e = g := by
  induction n generalizing g with
  | zero => exact h.bottom ht g hg hb
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.subtractLayer hs hp hc g hg hb
    obtain ⟨z,hz⟩ := ih _ ((D.fixed _).sub_mem hg (fixedTop hc x)) hx
    exact ⟨z + x, by rw [map_add, Pi.add_apply, hz, sub_add_cancel]⟩

end SimpleRestrictions

theorem simpleCoordinate : SimpleCoordinateStatement := by
  intro D L e T U hs hp hc ht h
  have hr : LinearMap.range ((LinearMap.proj e).comp T) = D.fixed (D.top e) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact SimpleRestrictions.fixedTop hc x
    · intro g hg
      obtain ⟨n,hn⟩ := L.bounded
      exact h.liftThrough hs hp hc ht n g hg (fun _ p _ he => (Nat.not_le.mpr (hn p) he).elim)
  refine ⟨hr, ?_⟩
  intro m hm X Y R _ _ _ _ B hB y
  obtain ⟨j,hx,hy⟩ := hB
  obtain ⟨g,hg,he⟩ := hy y
  rw [← hr] at hg
  obtain ⟨z,hz⟩ := hg
  obtain ⟨f, hf⟩ := D.source.kernel.mkQ_surjective z
  change D.source.classOf f = z at hf
  obtain ⟨x, hk⟩ := hx f
  refine ⟨x, funext fun i => ?_⟩
  rw [hk i, he i, ← hz, ← hf]
  exact (hm e f (j i)).symm

end Langlands.Stabilization.Global
