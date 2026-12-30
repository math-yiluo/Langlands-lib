import Langlands.Stabilization.Geometric.UnipotentMeasuredRepresentatives
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Transport from the local transfer quotient to the measured factor -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.QuotientIntegration MeasureTheory
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces

open GeometricTests RegularOrbit OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_locallyCompact place_locallyCompact
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {δ : ζ.RegularStableClass V} {w : V} {i : (G.localGroup w.val).Index}
    {C : Component (AtPlace F w.val)}
    {D : LocalTestData w.val} {j : D.I}

local instance pointMeasurable {v : Place F} (U : Component (AtPlace F v)) :
    MeasurableSpace U.points := borel _
local instance pointBorel {v : Place F} (U : Component (AtPlace F v)) :
    BorelSpace U.points := ⟨rfl⟩

namespace Argument

def fromComponent (e : C = (G.localGroup w.val).component i) (y : C.points)
    (m : QuotientMeasure y) : Argument G w.val := by
  subst C
  exact ⟨i,y,m⟩

def point {v : Place F} (t : Argument G v) : (G.localGroup v).toMultipleGroup.points :=
  ⟨t.j,t.y⟩

def orbitPoint {v : Place F} (t : Argument G v) (q : OrbitSpace t.y) :
    (G.localGroup v).toMultipleGroup.points :=
  ⟨t.j,twistedOrbitFunction (MonoidHom.id _) t.y id q⟩

private theorem present (e : C = (G.localGroup w.val).component i) (t : Argument G w.val)
    (ht : RegularAt W w t.point) (he : t.j = i) :
    ∃ (y : {y : C.points // C.StronglyRegular y}) (m : QuotientMeasure y.val),
      t = fromComponent e y.val m ∧ t.point = componentPoint e y.val := by
  subst C
  obtain ⟨l,y,m⟩ := t
  change l = i at he
  subst l
  exact ⟨⟨y,ht.1⟩,m,rfl,rfl⟩

private theorem transport (e : C = (G.localGroup w.val).component i) (y : C.points)
    (m : QuotientMeasure y) :
    let t := fromComponent e y m
    ∃ f : OrbitSpace y ≃ᵐ OrbitSpace t.y, MeasurePreserving f m.ν t.m.ν ∧
      ∀ q, t.orbitPoint (f q) =
        componentPoint e (twistedOrbitFunction (MonoidHom.id _) y id q) := by
  subst C
  exact ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,fun _ => rfl⟩

/-- On identical points the same two Haar measures are used in the Weil formula. -/
def UsesHaar (t : Argument G w.val) (e : D.C j = (G.localGroup w.val).component i)
    (b : D.OrbitalInputs) : Prop :=
  let := b.measures.topological j
  let := b.measures.countable j
  ∀ (y : D.Reg j) (m : QuotientMeasure y.val), t = fromComponent e y.val m →
    IsCompatible (D.stabilizer j y) (b.measures.dg j) (b.measures.orbit j y).dh m.ν

theorem identify {t : Argument G w.val} {e : D.C j = (G.localGroup w.val).component i}
    {b : D.OrbitalInputs} {s : D.Reg j} (ha : t.UsesHaar e b) (ht : RegularAt W w t.point)
    (hs : RationalAt (M := G) w (componentPoint e s.val) t.point) :
    ∃ f : LeftQuotient (D.stabilizer j s) ≃ᵐ OrbitSpace t.y,
      MeasurePreserving f (b.measures.quotient j s) t.m.ν ∧
        ∀ q, t.orbitPoint (f q) = componentPoint e ((D.ordinary j).orbitFunction s.val id q) := by
  let := b.measures.topological j
  let := b.measures.countable j
  have he : t.j = i := by
    obtain ⟨_,h⟩ := hs
    exact congrArg Sigma.fst h
  obtain ⟨y,m,htm,hp⟩ := present e t ht he
  rw [hp] at hs
  obtain ⟨x,hx⟩ := (componentPoint_rational e _ _).mp hs
  have hm : b.measures.quotient j y = m.ν :=
    IsCompatible.unique (b.measures.orbit j y).closed (b.measures.orbit j y).compat (ha y m htm)
  obtain ⟨f,hf,ef⟩ := b.coherent j s y 1 x (fun _ => Commute.one_left _) (by rwa [one_mul])
  rw [hm] at hf
  subst t
  obtain ⟨g,hg,eg⟩ := transport e y.val m
  refine ⟨f.trans g,hg.comp hf,?_⟩
  intro q
  refine (eg (f q)).trans ?_
  apply congrArg (componentPoint e)
  induction q using Quotient.inductionOn with
  | h z =>
    rw [ef]
    change (x⁻¹ * z)⁻¹ * y.val * (x⁻¹ * z) = z⁻¹ * s.val * z
    rw [← hx]
    group

end Argument

namespace FactorChoice

variable {A : L.FactorChoice δ} {x : G.Points V} {c : ↥δ.orbits}
    {s : D.Reg j}

theorem regular (A : L.FactorChoice δ) (w : V) (a : ↥(factors δ w)) :
    RegularAt W w (L.argument w (A.index w a)).point :=
  (show Occurs δ w _ from occurs_iff_mem.mpr ⟨a,A.mem w a⟩).regular

theorem OverPoint.finiteValues (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V)
    (h : A.OverPoint x) (hx : x ∈ c.val.val)
    (hw : w.val.isRight) (e : D.C j = (G.localGroup w.val).component (x.1 w))
    (hs : componentPoint e s.val = atPlace w x) (b : D.StableInputs)
    (ha : ∀ a, (L.argument w (A.index w a)).UsesHaar e b.toOrbitalInputs)
    (f : (L.places.tests w).Test) (g : D.Test) (k : ℂ)
    (hf : ∀ y, L.places.embed w f (componentPoint e y) = k * D.eval j y g) :
    ∃ d : ↥(factors δ w) ≃ ↥(b.R j s).reps, ∀ a,
      (L.places.tests w).orbital (A.index w a) f =
        k * b.toOrbitalInputs.classical ⟨j,(d a).val⟩ g := by
  obtain ⟨d,hd⟩ := h.finiteClasses hV hx hw e hs (b.R j s)
  refine ⟨d,fun a => ?_⟩
  let t := L.argument w (A.index w a)
  obtain ⟨u,hu,eu⟩ := Argument.identify (ha a) (A.regular w a) (hd a)
  rw [← (L.local_value w (A.index w a) f).2]
  have he : twistedOrbitFunction (MonoidHom.id _) t.y (fun y => L.places.embed w f ⟨t.j,y⟩) =
      fun q => L.places.embed w f (t.orbitPoint q) := by
    funext q
    induction q using Quotient.inductionOn with | h z => rfl
  change (∫ q, twistedOrbitFunction (MonoidHom.id _) t.y
    (fun y => L.places.embed w f ⟨t.j,y⟩) q ∂t.m.ν) =
    k * ∫ q, D.restrictOrbit j (d a).val g q ∂b.measures.quotient j (d a).val
  rw [he, ← hu.integral_comp' (fun q => L.places.embed w f (t.orbitPoint q)), ← integral_const_mul]
  congr 1
  funext q
  rw [eu,hf]
  induction q using Quotient.inductionOn with | h z => rfl

end FactorChoice

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
