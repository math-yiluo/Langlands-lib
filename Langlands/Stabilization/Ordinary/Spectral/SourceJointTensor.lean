import Langlands.Stabilization.Ordinary.Spectral.SourceJointSpans

/-! # Measured joint maps for the realized transfer tensor -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Ordinary.Spectral.SourceProducts.TensorMaps

open DiscreteDomain GeometricTests OrbitalLift RationalTest RegularOrbit ProjectionLifts
open RealizedLevels RealizedTests
attribute [local instance] sourceSupportedGroup Component.pointTopology partTopology
  orbitMeasurableSpace component_group component_hausdorff component_locallyCompact
  place_secondCountable place_locallyCompact component_secondCountable component_affine
  component_finiteType DiscreteCoverage.componentAffineHom

universe w r l
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}
  {M : D.Level} {N : Model M} {B : SourceProducts.{r,l} ↥M.finite}
  {Lv : TransferLevels G} (e : B.TensorMaps (Lv.tests D.ζ))
  {K : ArchCompact D.Z M.V} {L : LeviMeasuredPlaces.{0,0} D.ζ K}

local notation "E" => PlaceTests.Local (Lv.tests D.ζ) none
local notation "c" => LocalLabels.ofLevels Lv D.ζ

/-- The function of one finite place used by the transfer tensor. -/
def finiteValue (v : M.finite) (f : (B.atPlace v).Test)
    (x : (G.localGroup (.inr v.val)).toMultipleGroup.points) : ℂ :=
  (Lv.tests D.ζ (.inr v.val)).eval x.1 x.2 (e.finite v f)

/-- The entire joint archimedean test, read in the infinite slots of the level. -/
def infiniteValue (M : D.Level) (Lv : TransferLevels G) (f : (Lv.tests D.ζ).Local none)
    (x : ∀ i : InfiniteSlot M.V, (G.localGroup i.val.val).toMultipleGroup.points) : ℂ :=
  (f (fun w => (x ⟨⟨.inl w, M.arch w⟩, by simp⟩).1)).val
    (fun w => (x ⟨⟨.inl w, M.arch w⟩, by simp⟩).2)

/-- At each finite place the realized test belongs to the measured test space. -/
def MapsInto (L : LeviMeasuredPlaces.{0,0} D.ζ K) : Prop :=
  ∀ v f, e.finiteValue v f ∈ LinearMap.range (L.places.embed (finiteSlots M v).val)

variable {e}

def MapsInto.joint (u : e.MapsInto L) : B.JointMaps E L where
  finite
    | ⟨⟨.inr p,h⟩,_⟩, f => (u ⟨p,(M.finite_spec p).mpr h⟩ f).choose
    | ⟨⟨.inl _,_⟩,h⟩, _ => by cases h
  infinite := infiniteValue M Lv

theorem MapsInto.finite (u : e.MapsInto L) (v : M.finite) (f : (B.atPlace v).Test) :
    L.places.embed (finiteSlots M v).val (u.joint.finite (finiteSlots M v) f) =
      e.finiteValue v f :=
  (u v f).choose_spec

theorem MapsInto.function (u : e.MapsInto L) (f : ∀ i, B.tests E i) :
    u.joint.function f = (c).points M.arch (e.tensor f) := by
  funext x
  change _ = (c).pointEval M.arch x.1 x.2 (e.tensor f)
  rw [tensor_apply, LocalLabels.pointEval_tprod, ← (blockEquiv M).prod_comp,
    Fintype.prod_option, mul_comm]
  unfold JointMaps.function
  congr 1
  symm
  refine Fintype.prod_equiv (finiteSlots M) _ _ fun v => ?_
  exact (congrFun (u.finite v (f (some v))) (RegularOrbit.atPlace (finiteSlots M v).val x)).symm

theorem MapsInto.realizes (u : e.MapsInto L) (h : (coordinates Lv D.ζ).Fits M M.V)
    (hm : ∀ f, (c).points M.arch (e.tensor f) ∈ L.fullSpace) :
    u.joint.Realizes (e.product h) where
  mem f := by rw [u.function]; exact hm f
  agrees f k x := by
    rw [u.function, ← DiscreteDomain.geometric_apply]
    change _ = DiscreteDomain.geometric M (h.atLevel (e.tensor f)) _
    rw [geometric_atLevel M Lv h]
    rfl

variable {P : HaarFamily D.Z M.V} {frame : M.V → HaarFrame.{0}} {hζ : D.ζ.IsUnitary}
  {Q : N.basis.RegularNormalization}
local notation "ℒ" => P.measuredPlaces K frame hζ

theorem MapsInto.comparison (u : e.MapsInto (ℒ)) (h : (coordinates Lv D.ζ).Fits M M.V)
    (hm : ∀ f, (c).points M.arch (e.tensor f) ∈ (ℒ).fullSpace)
    (hs : ∀ v : M.finite, ∃ (s : (B.atPlace v).Stable) (S : Set (Regular (B.atPlace v).X.α)),
      s.Detects S ∧ Nonempty (s.Measured S P (finiteSlots M v).val (e.finiteValue v)))
    (hq : P.OnLifts Q) : B.JointComparison N (e.product h) := by
  refine ⟨Q,P,K,frame,hζ,u.joint,hq,u.realizes h hm,?_⟩
  intro v
  obtain ⟨s,S,hd,hs'⟩ := hs v
  refine ⟨s,S,hd,?_⟩
  simpa only [u.finite] using hs'

end Langlands.Stabilization.Ordinary.Spectral.SourceProducts.TensorMaps
