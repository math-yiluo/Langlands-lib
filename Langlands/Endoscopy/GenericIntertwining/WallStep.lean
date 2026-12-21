import Langlands.Endoscopy.GenericIntertwining.WallTransport
import Langlands.Endoscopy.GenericIntertwining.InnerReduction
import Langlands.Endoscopy.GenericIntertwining.RationalChain

/-! # A maximal step and its ambient entry integral from one inner operator -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false


open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct
open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G} {m : ℕ}

open Refinement

local instance wallPointCountable : SecondCountableTopology Γ :=
  let _ := Aubert.General.localField_secondCountableTopology k
  Aubert.General.rationalPoint_secondCountableTopology k G

local instance wallPointMeasurable : MeasurableSpace Γ := borel _
local instance wallPointBorel : BorelSpace Γ := ⟨rfl⟩

namespace WallData

/-- The choice of representative and target cocharacter at the wall. -/
structure ChosenLift (Z : WallData i m) where
  ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G
  w : Lift (datum Z.source) (datum ξ)
  mem : w.rep ∈ levi Z.larger
  level : w.rep ∈ Z.model.K
  target : moved Z.target w.rep = ξ
  torus : OnTorus i ξ

/-- The level supplies an actual lift for every class fixing the wall. -/
def fromClass (Z : WallData i m) [Mono i.hom.hom.left] (y : relativeWeylGroup i)
    (hy : relativeWeylCocharacterAction i y Z.boundary = Z.boundary) : ChosenLift Z where
  ξ := transport y Z.e
  w := Z.pairings.second Z.model.level 1 y
  mem := Z.mem_of_fixed (Z.model.level.choose y) hy
  level := (Z.model.level.choose y).mem
  target := (Z.model.level.choose y).conj Z.e
  torus := ⟨_, rfl⟩

namespace ChosenLift

variable {Z : WallData i m} (b : ChosenLift Z)

abbrev dest := endpoint b.mem b.target b.torus
abbrev chart := transported b.w b.mem b.target b.torus

variable [MeasurableSpace k] [BorelSpace k] {E : RootEntries m k}
    {N : Subgroup (RationalPoint k G.X)} {ρ : N →* ℂˣ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (c : EntryChart E {Z.label} b.w Z.model.K)
    (π : Representation ℂ (datum Z.source).M V) (hs : IsSmooth π)

local instance fieldCountable : SecondCountableTopology k :=
  Aubert.General.localField_secondCountableTopology k

local notation "A₀" => SmoothRep.of π hs
local notation "B₀" => SmoothRep.pullback b.w.levi.symm A₀

/-- The same inner operator supplies the entry integral for a product step
and the maximal coefficient input for the signed chain. -/
theorem step
    (J : (Z.left.inside A₀).representation.IntertwiningMap (b.dest.inside B₀).representation)
    (hi : b.chart.InnerIntegral (S := Z.left) (T := b.dest) (Y := complement b.w)
      (w := b.w) (hw := b.mem) π hs c.chart.measure J)
    (o : JacquetCell N) (ω : Module.Dual ℂ (Z.left.inside A₀))
    (ω' : Module.Dual ℂ (b.dest.inside B₀))
    (Ω : Whittaker.functionals N ρ ((datum Z.source).ind π))
    (Ω' : Whittaker.functionals N ρ ((datum b.ξ).ind (b.w.act π)))
    (h : IsOuterJacquet (S := Z.left) (A := A₀) o.long (ρ.comp (Subgroup.inclusion o.le)) o.μ ω Ω.val)
    (h' : IsOuterJacquet (S := b.dest) (A := B₀) o.long (ρ.comp (Subgroup.inclusion o.le)) o.μ ω' Ω'.val)
    (C : ℂ) (hC : ∀ φ, C * ω' (J φ) = ω φ) :
    c.Integrates π (induce J) ∧ MaximalInput (⟨π, induce J, Ω, Ω'⟩ : b.w.Segment ρ V) C := by
  let H := Z.model.K.toSubgroup.subgroupOf (levi Z.larger)
  have hc : IsCompact (H : Set (levi Z.larger)) :=
    (levi_isClosed Z.larger).isClosedEmbedding_subtypeVal.isCompact_preimage Z.model.compact
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc
  let a : Lift Z.left.ambientParabolic b.dest.ambientParabolic := b.w
  let : MeasurableSpace a.domain := borel _
  let : BorelSpace a.domain := ⟨rfl⟩
  have hK : (⟨b.w.rep, b.mem⟩ : levi Z.larger) ∈ H := b.level
  have hT := compact_containment Z.model.level.reductive b.ξ
  have hr := (b.chart.realizes_induce_iff (S := Z.left) (T := b.dest) (Y := complement b.w)
      (w := a) (hw := b.mem) π hs c.chart.measure hT H hK J).mpr hi
  refine ⟨?_, Or.inl (b.chart.reduces (S := Z.left) (T := b.dest) (Y := complement b.w)
      (w := a) (hw := b.mem) π hs c.chart.measure hT H hK
    (levi_isClosed Z.source) J hi o ω ω' Ω Ω' h h' C hC)⟩
  let : MeasurableSpace b.w.domain := borel _
  let : BorelSpace b.w.domain := ⟨rfl⟩
  have hR := (Lift.realizes_iff_radicalIntegral (w := b.w) b.chart.complement
    (compact_containment Z.model.level.reductive Z.source) π c.chart.measure (induce J)).mp hr
  intro f x
  exact (hasIntegral_map_equiv_iff (ρ := π) c.chart.param.toMeasurableEquiv (E.volume {Z.label})
    (fun y : complement b.w => (datum Z.source).eval π f
      (b.w.rep⁻¹ * ((y : (datum b.ξ).N) : Γ) * x)) _).mp (hR f x)

end ChosenLift
end WallData
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
