import Langlands.Endoscopy.GenericIntertwining.LevelHaar

/-! # Transfer from the inner radical at the wall with its own normalized Haar measure -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false


open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct
open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 800000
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

open HarmonicAnalysis
attribute [local instance] wallPointCountable wallPointMeasurable wallPointBorel

namespace WallData

omit [LocallyOfFiniteType G.X.hom] in
/-- The chosen representative of a wall class keeps the source on the torus. -/
theorem fromClass_source (Z : WallData i m) [Mono i.hom.hom.left] (y : relativeWeylGroup i)
    (hy : relativeWeylCocharacterAction i y Z.boundary = Z.boundary) :
    OnTorus i (moved Z.source (Z.fromClass y hy).w.rep) :=
  ⟨_, (Z.model.level.choose y).conj Z.t⟩

namespace ChosenLift

variable {Z : WallData i m} (b : ChosenLift Z)
    [MeasurableSpace k] [BorelSpace k] (T : Z.model.IntegralLift)
    (hsr : OnTorus i (moved Z.source b.w.rep)) (μ₀ : AdditiveHaarMeasure k)

local instance scalarCountable : SecondCountableTopology k :=
  Aubert.General.localField_secondCountableTopology k

local notation "Y₀" => Subgroup.subgroupOf b.dest.N (levi Z.larger)

/-- The mass in the literal radical of the target inside the larger Levi. -/
def InnerMass (μ₀ : AdditiveHaarMeasure k) (ν₀ : Measure Y₀) : Prop :=
  ν₀ {x | x.val.val ∈ Z.model.K} = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension b.w

/-- Identify the inversion subgroup and the literal inner radical. -/
def innerEquiv : complement b.w ≃ₜ* Y₀ := b.chart.inner

omit [BorelSpace k] in
/-- Pull back a normalized inner measure through the point-preserving radical isomorphism. -/
theorem pull_mass (ν₀ : Measure Y₀) (hν : b.InnerMass μ₀ ν₀) :
    LevelMass b.w Z.model.K μ₀ (ν₀.map b.innerEquiv.symm) := by
  have ho : IsOpen (inversionLevel b.w Z.model.K) :=
    Z.model.K.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  unfold LevelMass
  have hm : Measurable (⇑b.innerEquiv.symm) := b.innerEquiv.symm.continuous.measurable
  rw [Measure.map_apply hm ho.measurableSet]
  exact hν

/-- The one-label entry chart in the homogeneous coordinates of the actual lift. -/
def counted (T : Z.model.IntegralLift) (hsr : OnTorus i (moved Z.source b.w.rep))
    (μ₀ : AdditiveHaarMeasure k) : EntryChart (RootEntries.integral μ₀ (fun _ : Root m => inversionDimension b.w))
    {Z.label} b.w Z.model.K :=
  T.countedEntries b.w hsr b.torus μ₀ _ {Z.label} (by simp)

/-- The induced integral uses the given inner Haar measure exactly. -/
theorem inner_measure_eq (ν₀ : Measure Y₀) [ν₀.IsHaarMeasure] (hν : b.InnerMass μ₀ ν₀) :
    b.chart.innerMeasure (b.counted T hsr μ₀).chart.measure = ν₀ := by
  have : (ν₀.map b.innerEquiv.symm).IsHaarMeasure := b.innerEquiv.symm.isHaarMeasure_map ν₀
  have hf : Measurable (⇑b.innerEquiv) := b.innerEquiv.continuous.measurable
  have hg : Measurable (⇑b.innerEquiv.symm) := b.innerEquiv.symm.continuous.measurable
  change ((b.counted T hsr μ₀).chart.measure.map b.innerEquiv) = ν₀
  rw [(b.counted T hsr μ₀).measure_eq (by simp) _ (b.pull_mass μ₀ ν₀ hν),
    Measure.map_map hf hg]
  simp

variable {N : Subgroup (RationalPoint k G.X)} {ρ : N →* ℂˣ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (datum Z.source).M V) (hs : IsSmooth π)
local notation "A₀" => SmoothRep.of π hs
local notation "B₀" => SmoothRep.pullback b.w.levi.symm A₀

/-- The induced map viewed in the ambient parabolic models. -/
def ambientMap (J : (Z.left.inside A₀).representation.IntertwiningMap (b.dest.inside B₀).representation) :
    ((datum Z.source).ind π).IntertwiningMap ((datum b.ξ).ind (b.w.act π)) :=
  induce (S := Z.left) (T := b.dest) (A := A₀) (B := B₀) J

/-- An integral at the identity on the inner radical gives both inputs for a
maximal step of the intrinsic chain, with one and the same induced operator. -/
theorem intrinsicStep (ν₀ : Measure Y₀) [ν₀.IsHaarMeasure] (hν : b.InnerMass μ₀ ν₀)
    (J : (Z.left.inside A₀).representation.IntertwiningMap (b.dest.inside B₀).representation)
    (hi : ∀ φ : Z.left.inside A₀, HasIntegral (Z.left.innerRep A₀) ν₀
      (fun y : Y₀ => φ.1.1 ((⟨b.w.rep, b.mem⟩ : levi Z.larger)⁻¹ * y.val)) ((J φ).1.1 1))
    (o : JacquetCell N) (ω : Module.Dual ℂ (Z.left.inside A₀))
    (ω' : Module.Dual ℂ (b.dest.inside B₀))
    (Ω : Whittaker.functionals N ρ ((datum Z.source).ind π))
    (Ω' : Whittaker.functionals N ρ ((datum b.ξ).ind (b.w.act π)))
    (h : IsOuterJacquet (S := Z.left) (A := A₀) o.long (ρ.comp (Subgroup.inclusion o.le)) o.μ ω Ω.val)
    (h' : IsOuterJacquet (S := b.dest) (A := B₀) o.long (ρ.comp (Subgroup.inclusion o.le)) o.μ ω' Ω'.val)
    (C : ℂ) (hC : ∀ φ, C * ω' (J φ) = ω φ) :
    T.Integrates b.w hsr b.torus μ₀ π (b.ambientMap π hs J) ∧
      MaximalInput (⟨π, b.ambientMap π hs J, Ω, Ω'⟩ : b.w.Segment ρ V) C := by
  have hI : b.chart.InnerIntegral (S := Z.left) (T := b.dest) (Y := complement b.w)
      (w := b.w) (hw := b.mem) π hs (b.counted T hsr μ₀).chart.measure J := by
    rw [← b.inner_measure_eq T hsr μ₀ ν₀ hν] at hi
    exact hi
  obtain ⟨hentry, hmax⟩ := b.step (b.counted T hsr μ₀) π hs J hI o ω ω' Ω Ω' h h' C hC
  exact ⟨(T.countedEntries_iff b.w hsr b.torus μ₀ (fun _ => inversionDimension b.w)
    {Z.label} (by simp) π (b.ambientMap π hs J)).mp hentry, hmax⟩

end ChosenLift
end WallData
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
