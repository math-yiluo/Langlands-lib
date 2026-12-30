import Langlands.Stabilization.Geometric.UnipotentFiniteDescent
import Langlands.Stabilization.Geometric.UnipotentJointParabolic
import Langlands.Stabilization.Geometric.UnipotentJointRepresentatives

/-! # Measured transfer from joint parabolic tests -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit.MeasuredRow

open TransferRow GeometricTests LeviMeasuredPlaces
attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {A B C D : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d}
    {z : InfiniteData.regular (fun w => N.locus (.inl w))}
    {q : InfiniteData.regular (fun w => M.locus (.inl w))}
    {J : ∀ w, OrbitMap N M (.inl w) (InfiniteData.localRow z w) (InfiniteData.localRow q w)}
    (R : ∀ w, MeasuredRow (J w))

/-- Constant term evaluated jointly at all infinite places on each matching tuple. -/
def JointConstantTerm (f : A.infinite.Test) (u : C.infinite.Test) : Prop :=
  ∀ (p : C.infinite.Index) (hp : ∀ w, (N.locus (.inl w)).image (z.val w) (p w)),
    ∀ y, (u (fun w => (p w).1)).val y = Parabolic.jointConstant
      (C := C.infinite) (A := A.infinite) (j := fun w => (p w).1)
      (l := fun w => ((J w).lift (p w) (hp w)).1)
      (fun w => (R w).chart (p w) (hp w)) f y

theorem jointSource {f : A.infinite.Test} {u : C.infinite.Test}
    (hf : ∀ l, Continuous (f l).val) (hu : JointConstantTerm R f u)
    (p : C.infinite.Index) (hp : ∀ w, (N.locus (.inl w)).image (z.val w) (p w)) :
    c.joint.orbital p u = (∏ w, (R w).scale (p w)) *
      a.joint.orbital (fun w => (J w).lift (p w) (hp w)) f :=
  Parabolic.joint_normalized c.joint a.joint p (fun w => (J w).lift (p w) (hp w))
    (fun w => (R w).chart (p w) (hp w)) (fun w => (R w).common (p w) (hp w))
    (fun w => (R w).jacobian (p w) (hp w)) f u (hf _) (hu p hp) _
    (fun w => (R w).scale_spec (p w) (hp w))

variable {G : GlobalKGroup F} {W : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {δ : ζ.RegularStableClass V} {x : G.Points V} {o : ↥δ.orbits} {U : L.FactorChoice δ}
    (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V)
    {φ : L.fullSpace} (T : L.JointTest φ)

def jointPath (h : U.OverPoint x) (hx : x ∈ o.val.val)
    {f : A.infinite.Test} {u : C.infinite.Test} {g : D.infinite.Test}
    (hf : ∀ l, Continuous (f l).val)
    (hu : JointConstantTerm R f u) (hg : N.family.MatchesLocal none u g)
    (k : InfinitePlace F → ℂ) (r : InfinitePlace F → ℂˣ)
    (hr : ∀ w, (R w).FactorLaw (k w) (r w))
    (e : ∀ w, (D (.inl w)).C (z.val w).1 =
      (G.localGroup (.inl w)).component (x.1 (archPlace hV w).val))
    (hs : ∀ w, componentPoint (G := G) (w := (archPlace hV w).val) (e w) (z.val w).2.val =
      atPlace (archPlace hV w).val x)
    (ha : ∀ w t, (L.argument (archPlace hV w).val (U.index (archPlace hV w).val t)).UsesHaar
      (e w) (d.atPlace (.inl w)).toOrbitalInputs)
    (hφ : T.OnTuple hV (B := D.infinite) (j := fun w => (z.val w).1)
      (x := x) e g (∏ w, k w)) :
    JointPath N M q f (fun t : Selected hV δ x => (T.integrals U).joint t.val) := by
  let E := h.jointValues hV T hx (fun w => d.atPlace (.inl w)) d.joint z.val e hs ha g _ hφ
  refine ⟨z,fun w => (R w).change (k w) (r w) (hr w),u,g,hg,
    jointSource R hf hu,E.choose,?_⟩
  intro t
  refine (E.choose_spec t).trans ?_
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro w _
  exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    ((D (.inl w)).weight_pos (z.val w).1 (z.val w).2).ne')).symm

end Langlands.Stabilization.Geometric.RegularOrbit.MeasuredRow
