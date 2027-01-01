import Langlands.Stabilization.Geometric.UnipotentTargetLevi
import Langlands.Stabilization.Geometric.UnipotentNormalizedDescent

/-! # Transfer followed by parabolic restriction on the target -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open GeometricTests LeviMeasuredPlaces TransferRow
attribute [local instance] Component.pointTopology partTopology

variable {F : Type} [Field F] [NumberField F] {A B D : PlaceTests F}
    {a : A.Source} {b : B.Target} {d : D.Target} {M : PlaceMatching a b}
    {G : GlobalKGroup F} {W : GlobalCentralTorus G} {ζ : W.Character}
    {V : Finset (Place F)} {δ : ζ.RegularStableClass V}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {x : G.Points V} {o : ↥δ.orbits} {U : L.FactorChoice δ}

/-- Leave the source and its orbital integrals unchanged and retain the
multiplier needed on the target. -/
def RowChange.scaled (M : PlaceMatching a b) (v : Place F) (q : (M.locus v).regular)
    (r : ℂˣ) : RowChange M M v q q where
  toOrbitMap := OrbitMap.refl M v q
  k _ := 1
  t := r
  r := r
  factor _ _ := by simp [OrbitMap.refl]

namespace TargetLevi

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

section Finite

variable {w : FinitePlace F} (hw : Sum.inr w ∈ V) {z : (D (.inr w)).Index}
    {q : (M.locus (.inr w)).regular}
    (R : TargetLevi (d.atPlace (.inr w)) (b.atPlace (.inr w)) z q.val)

def finitePath (h : U.OverPoint x) (hx : x ∈ o.val.val)
    {f : (A (.inr w)).Test} {g : (B (.inr w)).Test} {u : (D (.inr w)).Test}
    (hg : M.family.MatchesLocal (some w) f g)
    (hu : ∀ y, (D (.inr w)).eval z.1 y u = R.chart.constant g y) (r : ℂˣ)
    (e : (D (.inr w)).C z.1 = (G.localGroup (.inr w)).component (x.1 ⟨.inr w,hw⟩))
    (hs : componentPoint (G := G) (w := (⟨.inr w,hw⟩ : V)) e z.2.val = atPlace ⟨.inr w,hw⟩ x)
    (ha : ∀ t, (L.argument ⟨.inr w,hw⟩ (U.index ⟨.inr w,hw⟩ t)).UsesHaar
      (w := (⟨.inr w,hw⟩ : V)) e (d.atPlace (.inr w)).toOrbitalInputs)
    (φ : (L.places.tests ⟨.inr w,hw⟩).Test)
    (hφ : ∀ y, L.places.embed ⟨.inr w,hw⟩ φ (componentPoint (G := G)
      (w := (⟨.inr w,hw⟩ : V)) e y) =
        ((r : ℂ) * ((D (.inr w)).weight z.1 z.2 : ℂ)) * (D (.inr w)).eval z.1 y u) :
    FinitePath M M w q f (fun t : ↥(factors δ ⟨.inr w,hw⟩) =>
      (L.places.tests ⟨.inr w,hw⟩).orbital (U.index ⟨.inr w,hw⟩ t) φ) := by
  have hc : Continuous (g q.val.1).val := (show IsLocallyConstant (g q.val.1).val from
    (g q.val.1).property.1).continuous
  let E := h.finiteValues hV hx (w := (⟨.inr w,hw⟩ : V)) (by simp) e hs
    (d.atPlace (.inr w)) ha φ u _ hφ
  refine ⟨q,RowChange.scaled M _ q r,f,g,hg,fun p hp => (one_mul _).symm,
    E.choose.trans R.classes,?_⟩
  intro t
  refine (E.choose_spec t).trans ?_
  dsimp only [RowChange.scaled,Equiv.trans_apply]
  rw [mul_assoc,R.value g u hc hu,mul_assoc]

end Finite

section Joint

variable {z : D.infinite.Index} {q : InfiniteData.regular (fun w => M.locus (.inl w))}
    (R : ∀ w, TargetLevi (d.atPlace (.inl w)) (b.atPlace (.inl w)) (z w) (q.val w))
    {φ : L.fullSpace} (T : L.JointTest φ)

def jointPath (h : U.OverPoint x) (hx : x ∈ o.val.val)
    {f : A.infinite.Test} {g : B.infinite.Test} {u : D.infinite.Test}
    (hg : M.family.MatchesLocal none f g) (hc : Continuous (g (fun w => (q.val w).1)).val)
    (hu : ∀ y, (u (fun w => (z w).1)).val y = Parabolic.jointConstant
      (C := D.infinite) (A := B.infinite) (j := fun w => (z w).1) (l := fun w => (q.val w).1)
        (fun w => (R w).chart) g y) (r : InfinitePlace F → ℂˣ)
    (e : ∀ w, (D (.inl w)).C (z w).1 =
      (G.localGroup (.inl w)).component (x.1 (archPlace hV w).val))
    (hs : ∀ w, componentPoint (G := G) (w := (archPlace hV w).val) (e w) (z w).2.val =
      atPlace (archPlace hV w).val x)
    (ha : ∀ w t, (L.argument (archPlace hV w).val (U.index (archPlace hV w).val t)).UsesHaar
      (e w) (d.atPlace (.inl w)).toOrbitalInputs)
    (hφ : T.OnTuple hV (B := D.infinite) (j := fun w => (z w).1) (x := x) e u
      (∏ w, (r w : ℂ) * ((D (.inl w)).weight (z w).1 (z w).2 : ℂ))) :
    JointPath M M q f (fun t : Selected hV δ x => (T.integrals U).joint t.val) := by
  let E := h.jointValues hV T hx (fun w => d.atPlace (.inl w)) d.joint z e hs ha u _ hφ
  refine ⟨q,fun w => RowChange.scaled M _ (InfiniteData.localRow q w) (r w),f,g,hg,
    ?_,E.choose.trans (jointClasses R),?_⟩
  · intro p hp
    simp only [RowChange.scaled,OrbitMap.refl,Finset.prod_const_one,one_mul]
  · intro t
    refine (E.choose_spec t).trans ?_
    dsimp only [RowChange.scaled,Equiv.trans_apply,InfiniteData.localRow]
    generalize E.choose t = s
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,mul_assoc,mul_assoc]
    exact congrArg (_ * ·) (joint_value R d.joint b.joint g u hc hu s)

end Joint
end TargetLevi
end Langlands.Stabilization.Geometric.RegularOrbit
