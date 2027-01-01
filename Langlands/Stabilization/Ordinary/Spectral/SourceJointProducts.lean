import Langlands.Stabilization.Ordinary.Spectral.SourceMeasuredRows
import Langlands.Stabilization.Ordinary.Spectral.SourceElimination

/-! # Stable source product conditions from local measured comparisons -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Ordinary.Spectral.SourceProducts
open DiscreteDomain GeometricTests OrbitalLift RationalTest RegularOrbit ProjectionLifts
attribute [local instance] sourceSupportedGroup Component.pointTopology partTopology
  orbitMeasurableSpace component_group component_hausdorff component_locallyCompact
  place_secondCountable place_locallyCompact component_secondCountable

universe w r l
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}
  {M : D.Level} {N : Model M} {B : SourceProducts.{r,l} ↥M.finite}
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {K : ArchCompact D.Z M.V} {L : LeviMeasuredPlaces.{0,0} D.ζ K}

def finiteSlots (M : D.Level) : ↥M.finite ≃ FiniteSlot M.V where
  toFun v := ⟨⟨.inr v.val, (M.finite_spec _).mp v.property⟩, rfl⟩
  invFun
    | ⟨⟨.inr v,h⟩,_⟩ => ⟨v, (M.finite_spec _).mpr h⟩
    | ⟨⟨.inl _,_⟩,h⟩ => by cases h
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨_|_,_⟩,h⟩
    · cases h
    · rfl

/-- Finite test maps and one function on the joint infinite points. -/
structure JointMaps (B : SourceProducts.{r,l} ↥M.finite) (E : Type)
    (L : LeviMeasuredPlaces.{0,0} D.ζ K) where
  finite : ∀ i : FiniteSlot M.V, (B.atPlace ((finiteSlots M).symm i)).Test →
    (L.places.tests i.val).Test
  infinite : E → (∀ i : InfiniteSlot M.V, (G.localGroup i.val.val).toMultipleGroup.points) → ℂ

namespace JointMaps
variable (J : JointMaps B E L)

def function (f : ∀ j, B.tests E j) (x : G.Points M.V) : ℂ :=
  (∏ i : FiniteSlot M.V, L.places.embed i.val (J.finite i (f (some ((finiteSlots M).symm i))))
    (RegularOrbit.atPlace i.val x)) * J.infinite (f none) (fun i => RegularOrbit.atPlace i.val x)

/-- Analytic membership of the product, and the test identity on the
height subgroup for each global component. -/
structure Realizes (J : JointMaps B E L) (p : MultilinearMap ℂ (B.tests E) M.Tests) : Prop where
  mem : ∀ f, J.function f ∈ L.fullSpace
  agrees : ∀ f k (x : D.Z.domain M.V (G.indices M.V k)),
    J.function f ⟨G.indices M.V k,x.val⟩ = (p f k).val (localPoint M k x)

variable {J} {p : MultilinearMap ℂ (B.tests E) M.Tests}

def Realizes.family (h : J.Realizes p) : Family L (B.tests E) where
  full f := ⟨J.function f,h.mem f⟩
  test f := {
    finite := fun i => J.finite i (f (some ((finiteSlots M).symm i)))
    joint := J.infinite (f none)
    product := fun _ => rfl }

theorem Realizes.slot (h : J.Realizes p) (v : M.finite) :
    h.family.AtSlot (some v) (finiteSlots M v) (J.finite (finiteSlots M v)) where
  at_slot := fun _ => rfl
  off_slot := by
    intro f y i hi
    have he : some ((finiteSlots M).symm i) ≠ some v := by
      intro e
      exact hi ((finiteSlots M).symm_apply_eq.mp (Option.some.inj e))
    exact congrArg (J.finite i) (Function.update_of_ne he y f)
  infinite := fun f y => congrArg J.infinite (Function.update_of_ne (show none ≠ some v by simp) y f)

theorem Realizes.restrict (h : J.Realizes p) (N : Model M) (f : ∀ j, B.tests E j) :
    L.restrictHeight (h.family.full f) = (N.realize (p f)).val := by
  funext ⟨j,x⟩
  obtain ⟨k,rfl⟩ := G.onto M.V j
  exact (h.agrees f k x).trans (N.realize_apply (p f) k x).symm

variable {P : HaarFamily D.Z M.V} {frame : M.V → HaarFrame.{0}} {hζ : D.ζ.IsUnitary}
  {Q : N.basis.RegularNormalization}
local notation "ℒ" => P.measuredPlaces K frame hζ

/-- Each finite test map matches the local measured fibres on a set
that detects all the stable source evaluations. -/
def Matches (J : JointMaps B E (ℒ)) : Prop :=
  ∀ v : M.finite, ∃ (s : (B.atPlace v).Stable) (S : Set (Regular (B.atPlace v).X.α)),
    s.Detects S ∧ Nonempty (s.Measured S P (finiteSlots M v).val
      (fun y => (ℒ).places.embed _ (J.finite (finiteSlots M v) y)))

theorem supports {J : JointMaps B E (ℒ)} (h : J.Realizes p) (hs : J.Matches)
    (hw : P.OnLifts Q) : (B.minimal E).Supports p N.stableRow := by
  obtain ⟨C⟩ := ProjectionLifts.exists_of_covers (P.measuredPlaces_cover K frame hζ) Q
  rintro (_ | v) hv a
  · exact (hv rfl).elim
  obtain ⟨s,S,hd,⟨U⟩⟩ := hs v
  refine ⟨s.sampled S a,?_,?_⟩
  · exact factors_regular C h.family (J.finite (finiteSlots M v)) hw (h.slot v)
      ((U.fibreRows a).separates C hw (s.sampled_fixed S a)) p N.realize (h.restrict N)
  · change ComponentCover (localTarget (some B.aux) (some '' B.S) (B.K E) (B.D E) (some v)) _ _
    rw [B.localTarget_eq E v]
    exact hd.cover (B.remainder v) a

end JointMaps
end Langlands.Stabilization.Ordinary.Spectral.SourceProducts
