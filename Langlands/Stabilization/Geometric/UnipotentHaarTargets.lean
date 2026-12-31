import Langlands.Stabilization.Geometric.UnipotentHaarPlaces
import Langlands.Stabilization.Geometric.RegularPlaceTransport

/-! # Haar comparison on the target components of regular transfer -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.Endoscopy.SimultaneousTransfer Langlands.QuotientIntegration MeasureTheory
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.HaarFamily

open GeometricTests OrbitalLift Ordinary.RationalTest RegularOrbit LeviMeasuredPlaces
attribute [local instance] Component.pointTopology component_locallyCompact place_locallyCompact
  LeviMeasuredPlaces.pointMeasurable LeviMeasuredPlaces.pointBorel
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {δ : ζ.RegularStableClass V} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {K : ArchCompact W V} {frame : V → HaarFrame.{0}} {hζ : ζ.IsUnitary}
    {P : HaarFamily W V} {w : V} {i : (G.localGroup w.val).Index}
    {C : Component (AtPlace F w.val)} {B : LocalTestData w.val} {j : B.I}

def ambientOn (P : HaarFamily W V) (e : C = (G.localGroup w.val).component i) :
    Measure C.points := by
  subst C
  exact P.ambient w i

def imageOn (P : HaarFamily W V) (e : C = (G.localGroup w.val).component i) :
    C.points → Measure C.points := by
  subst C
  exact P.image w i

private theorem withImage (e : C = (G.localGroup w.val).component i)
    [IsTopologicalGroup C.points] (y : C.points) (m : QuotientMeasure y)
    (h : let t := Argument.fromComponent e y m
         P.LocalAt w t.j t.m) :
    WithImage m (P.ambientOn e) (P.imageOn e y) := by
  subst C
  exact h

private theorem point_eq (e : C = (G.localGroup w.val).component i) (y : C.points)
    (m : QuotientMeasure y) :
    (Argument.fromComponent e y m).point = componentPoint (G := G) (w := w) e y := by
  subst C
  rfl

/-- Compare the measures before quotienting. Only centralizers of
points occurring in the given regular stable class need be compared. -/
def TargetMeasures (P : HaarFamily W V) (δ : ζ.RegularStableClass V)
    (e : B.C j = (G.localGroup w.val).component i) (b : B.OrbitalInputs) : Prop :=
  let := b.measures.topological j
  let := b.measures.countable j
  b.measures.dg j = P.ambientOn e ∧ ∀ y : B.Reg j,
    Occurs δ w (componentPoint e y.val) →
      (b.measures.orbit j y).dh.map Subtype.val = P.imageOn e y.val

theorem TargetMeasures.uses {e : B.C j = (G.localGroup w.val).component i}
    {b : B.OrbitalInputs} (h : P.TargetMeasures δ e b) (t : Argument G w.val)
    (ht : P.LocalAt w t.j t.m) (ho : Occurs δ w t.point) : t.UsesHaar e b := by
  let := b.measures.topological j
  let := b.measures.countable j
  intro y m he
  subst t
  rw [point_eq] at ho
  obtain ⟨v,_,_,hv,hv'⟩ := withImage (P := P) e y.val m ht
  have eq : v = (b.measures.orbit j y).dh :=
    (MeasurableEmbedding.subtype_coe (b.measures.orbit j y).closed.measurableSet).map_injective
      (hv.trans (h.2 y ho).symm)
  subst v
  rw [← h.1] at hv'
  exact hv'

variable {N : D.RegularNormalization}

theorem TargetMeasures.factor {e : B.C j = (G.localGroup w.val).component i}
    {b : B.OrbitalInputs} (h : P.TargetMeasures δ e b) (hw : P.OnLifts N)
    (A : (P.measuredPlaces K frame hζ).FactorChoice δ) (a : ↥(RegularOrbit.factors δ w)) :
    ((P.measuredPlaces K frame hζ).argument w (A.index w a)).UsesHaar e b :=
  h.uses _ (factor_normalized hw A w a) (occurs_iff_mem.mpr ⟨a,A.mem w a⟩)

theorem simultaneous_choice (P : HaarFamily W V) (K : ArchCompact W V)
    (frame : V → HaarFrame.{0}) (hζ : ζ.IsUnitary) (R : DistributionBasis.RegularLifts δ)
    (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V) :
    ∃ A : (P.measuredPlaces K frame hζ).FactorChoice δ, A.Coherent ∧
      ∀ i : ↥R.represented, A.OverPoint (R.pointOf i) := by
  let c : ↥δ.orbits := ⟨δ.nonempty.choose,δ.nonempty.choose_spec⟩
  let x : G.Points V := ⟨R.component c,(R.point c).val⟩
  have hx : x ∈ c.val.val := by
    rw [← R.represents]
    exact W.mem_orbit _ _ _
  obtain ⟨A,ha⟩ := FactorChoice.overPoint_exists hV (P.measuredPlaces_cover K frame hζ) hx
  exact ⟨A,ha.coherent,fun i => ha.change (R.stable c (R.orbitOf i))⟩

end Langlands.Stabilization.Geometric.HaarFamily
