import Langlands.Stabilization.Geometric.UnipotentComponentClasses

/-! # Measured local arguments for the stable transversals -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces.FactorChoice

open GeometricTests RegularOrbit

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {δ : ζ.RegularStableClass V} {c : ↥δ.orbits} {x y : G.Points V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (A : L.FactorChoice δ)

def localPoint (w : V) (a : ↥(factors δ w)) : (G.localGroup w.val).toMultipleGroup.points :=
  let t := L.argument w (A.index w a)
  ⟨t.j,t.y⟩

/-- Fix the geometric lift of the stable class at every place. -/
def OverPoint (x : G.Points V) : Prop :=
  ∀ w a, GeometricAt (M := G) w (atPlace w x) (A.localPoint w a)

variable {A}

theorem OverPoint.coherent (h : A.OverPoint x) : A.Coherent := by
  intro w a b
  have hh := (h w a).across (h w b)
  dsimp only [GeometricAt,localPoint] at hh
  exact hh

theorem OverPoint.change (h : A.OverPoint x)
    (hy : ∀ w : V, GeometricAt (M := G) w (atPlace w x) (atPlace w y)) :
    A.OverPoint y :=
  fun w a => (hy w).across (h w a)

theorem occurs_point (hx : x ∈ c.val.val) (w : V) : Occurs δ w (atPlace w x) :=
  ⟨c.val,c.property,x,hx,rfl⟩

include hV in
theorem overPoint_exists (h : L.CoversRegular) (hx : x ∈ c.val.val) :
    ∃ A : L.FactorChoice δ, A.OverPoint x := by
  have hit (w : V) (a : ↥(factors δ w)) :
      ∃ k : (L.places.tests w).Index,
        let t := L.argument w k
        (⟨t.j,t.y⟩ : (G.localGroup w.val).toMultipleGroup.points) ∈ a.val ∧
          GeometricAt (M := G) w (atPlace w x) ⟨t.j,t.y⟩ := by
    obtain ⟨q,hq,hg⟩ := exists_geometric hV (occurs_point hx w) a
    have ho : Occurs δ w q := occurs_iff_mem.mpr ⟨a,hq⟩
    obtain ⟨k,hk⟩ := h w q.1 q.2 ho.regular.1
    refine ⟨k,?_⟩
    dsimp only
    rw [hk]
    exact ⟨hq,hg⟩
  choose k hk using hit
  exact ⟨⟨k,fun w a => (hk w a).1⟩,fun w a => (hk w a).2⟩

variable {w : V} {D : LocalTestData w.val} {j : D.I} {s : D.Reg j}

include hV in
theorem OverPoint.rational (h : A.OverPoint x)
    (e : D.C j = (G.localGroup w.val).component (x.1 w))
    (hs : componentPoint e s.val = atPlace w x)
    (R : D.Representatives j s) (r : ↥R.reps) (a : ↥(factors δ w))
    (ha : componentPoint e r.val.val ∈ a.val) :
    RationalAt (M := G) w (componentPoint e r.val.val) (A.localPoint w a) := by
  have hg := (componentPoint_geometric e _ _).mpr (R.stable _ r.property)
  rw [hs] at hg
  exact (same_factor_iff hV (a := a) (b := a) ha (A.mem w a) (hg.across (h w a))).mp rfl

include hV in
theorem OverPoint.finiteClasses (h : A.OverPoint x) (hx : x ∈ c.val.val)
    (hw : w.val.isRight) (e : D.C j = (G.localGroup w.val).component (x.1 w))
    (hs : componentPoint e s.val = atPlace w x) (R : D.Representatives j s) :
    ∃ d : ↥(factors δ w) ≃ ↥R.reps, ∀ a,
      RationalAt (M := G) w (componentPoint e (d a).val.val) (A.localPoint w a) := by
  have hp : Occurs δ w (componentPoint e s.val) := hs.symm ▸ occurs_point hx w
  obtain ⟨d,hd⟩ := finiteIndex hV e R hp hw
  refine ⟨d.symm, fun a => h.rational hV e hs R _ a ?_⟩
  simpa only [Equiv.apply_symm_apply] using hd (d.symm a)

theorem OverPoint.jointClasses (h : A.OverPoint x) (hx : x ∈ c.val.val)
    {B : InfiniteData F} (b : ∀ v, (B v).StableInputs) (s : B.Index)
    (e : ∀ v, (B v).C (s v).1 = (G.localGroup (.inl v)).component (x.1 (archPlace hV v).val))
    (hs : ∀ v, componentPoint (G := G) (w := (archPlace hV v).val) (e v) (s v).2.val =
      atPlace (archPlace hV v).val x) :
    ∃ d : Selected hV δ x ≃ ↥(InfiniteData.representatives b s), ∀ p v,
      RationalAt (M := G) (archPlace hV v).val (componentPoint (e v) ((d p).val v).val)
        (A.localPoint (archPlace hV v).val (p.val.val (archPlace hV v))) := by
  let R := fun v => (b v).R (s v).1 (s v).2
  have hp (v) : Occurs δ (archPlace hV v).val (componentPoint (e v) (s v).2.val) :=
    (hs v).symm ▸ occurs_point hx _
  let d := fun v => representativeIndex hV (e v) (R v) (hp v)
  refine ⟨transversalEquiv hV (fun v => (R v).reps) hx (fun v => (d v).symm), ?_⟩
  intro p v
  let a := extract hV x p v
  apply h.rational hV (e v) (hs v) (R v) ((d v).symm a)
  have ha := representativeIndex_mem hV (e v) (R v) (hp v) ((d v).symm a)
  change componentPoint (e v) _ ∈ (d v ((d v).symm a)).val.val at ha
  rw [Equiv.apply_symm_apply] at ha
  exact ha

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces.FactorChoice
