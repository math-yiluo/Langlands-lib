import Langlands.Stabilization.Geometric.UnipotentRepresentativeMeasures

/-! # Joint transfer integrals on a selected component pattern -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.QuotientIntegration MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces

open GeometricTests RegularOrbit OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_secondCountable place_locallyCompact component_secondCountable
  orbitSnd orbitLC orbitT2
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private theorem product_change {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : ι → Type} {Y : κ → Type} [∀ i, MeasurableSpace (X i)] [∀ j, MeasurableSpace (Y j)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ j, Measure (Y j)) [∀ j, SigmaFinite (ν j)]
    (d : ι ≃ κ) (e : ∀ i, X i ≃ᵐ Y (d i)) (he : ∀ i, MeasurePreserving (e i) (μ i) (ν (d i)))
    (f : (∀ i, X i) → ℂ) (g : (∀ j, Y j) → ℂ) (k : ℂ)
    (h : ∀ x y, (∀ i, y (d i) = e i (x i)) → g y = k * f x) :
    (∫ y, g y ∂Measure.pi ν) = k * ∫ x, f x ∂Measure.pi μ := by
  let u := MeasurableEquiv.piCongrRight e
  let v := MeasurableEquiv.piCongrLeft Y d
  have hu : MeasurePreserving u (Measure.pi μ) (Measure.pi fun i => ν (d i)) :=
    measurePreserving_pi μ (fun i => ν (d i)) (f := fun i => e i) he
  have hv : MeasurePreserving v (Measure.pi fun i => ν (d i)) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν d
  have heq : MeasurePreserving (u.trans v) (Measure.pi μ) (Measure.pi ν) := hv.comp hu
  rw [← heq.integral_comp' g, ← integral_const_mul]
  congr 1
  funext x
  exact h x _ (fun i => MeasurableEquiv.piCongrLeft_apply_apply d (u x) i)

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {δ : ζ.RegularStableClass V} {x : G.Points V} {c : ↥δ.orbits}
    (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V)
    {B : InfiniteData F} {f : L.fullSpace} (J : L.JointTest f)

def archEquiv : InfinitePlace F ≃ {i : V // ¬ i.val.isRight} :=
  Equiv.ofBijective (archPlace hV) (by
    constructor
    · intro v w h
      exact Sum.inl.inj (congrArg (fun t => t.val.val) h)
    · rintro ⟨⟨v|v,hv⟩,h⟩
      · exact ⟨v,rfl⟩
      · simp at h)

namespace JointTest

/-- The restrictions of the two joint functions agree up to one scalar on
the designated tuple of components. -/
def OnTuple {j : B.Label}
    (e : ∀ v, (B v).C (j v) = (G.localGroup (.inl v)).component (x.1 (archPlace hV v).val))
    (g : B.Test) (k : ℂ) : Prop :=
  ∀ (u : ∀ i : {i : V // ¬ i.val.isRight}, (G.localGroup i.val.val).toMultipleGroup.points)
    (y : B.Points j), (∀ v, u (archPlace hV v) =
      componentPoint (G := G) (w := (archPlace hV v).val) (e v) (y v)) →
    J.joint u = k * (g j).val y

theorem identify (a : ∀ i : {i : V // ¬ i.val.isRight}, (L.places.tests i.val).Index)
    (b : ∀ v, (B v).OrbitalInputs) (H : InfiniteData.Integrals b) (p : B.Index)
    (e : ∀ v, (B v).C (p v).1 = (G.localGroup (.inl v)).component (x.1 (archPlace hV v).val))
    (ha : ∀ v, let i := archPlace hV v
               let t := L.argument i.val (a i)
               t.UsesHaar (e v) (b v) ∧ RegularAt W i.val t.point ∧
                 RationalAt (M := G) i.val (componentPoint (e v) (p v).2.val) t.point)
    (g : B.Test) (k : ℂ) (hg : J.OnTuple hV (j := fun v => (p v).1) (x := x) e g k) :
    J.infiniteIntegral a = k * H.classical p g := by
  let t := fun i : {i : V // ¬ i.val.isRight} => L.argument i.val (a i)
  let ν := fun i => (t i).m.ν
  let vol := fun v => (b v).measures.quotient (p v).1 (p v).2
  have hreg : ∀ i, (ν i).Regular := fun i => (t i).m.regular
  have hσ : ∀ i, SigmaFinite (ν i) := fun i => inferInstance
  choose u hu eu using fun v => Argument.identify (ha v).1 (ha v).2.1 (ha v).2.2
  refine product_change vol ν (archEquiv hV) u hu (InfiniteData.restrictOrbit p g)
    (fun z => J.joint fun i => (t i).orbitPoint (z i)) k ?_
  intro q z hz
  apply hg _ (InfiniteData.point p q)
  intro v
  exact (congrArg (t (archPlace hV v)).orbitPoint (hz v)).trans (eu v (q v))

end JointTest

theorem FactorChoice.OverPoint.jointValues {A : L.FactorChoice δ}
    (h : A.OverPoint x) (hx : x ∈ c.val.val)
    (b : ∀ v, (B v).StableInputs)
    (H : InfiniteData.Integrals (fun v => (b v).toOrbitalInputs)) (s : B.Index)
    (e : ∀ v, (B v).C (s v).1 = (G.localGroup (.inl v)).component (x.1 (archPlace hV v).val))
    (hs : ∀ v, componentPoint (G := G) (w := (archPlace hV v).val) (e v) (s v).2.val =
      atPlace (archPlace hV v).val x)
    (ha : ∀ v a, (L.argument (archPlace hV v).val (A.index (archPlace hV v).val a)).UsesHaar
      (e v) (b v).toOrbitalInputs)
    (g : B.Test) (k : ℂ) (hg : J.OnTuple hV (j := fun v => (s v).1) (x := x) e g k) :
    ∃ d : Selected hV δ x ≃ ↥(InfiniteData.representatives b s), ∀ r,
      (J.integrals A).joint r.val =
        k * H.classical (fun v => ⟨(s v).1,(d r).val v⟩) g := by
  obtain ⟨d,hd⟩ := h.jointClasses hV hx b s e hs
  refine ⟨d,fun r => J.identify hV (x := x) (fun i => A.index i.val (r.val.val i))
    _ H (fun v => ⟨(s v).1,(d r).val v⟩) e ?_ g k hg⟩
  exact fun v => ⟨ha v _,A.regular _ _,hd r v⟩

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
