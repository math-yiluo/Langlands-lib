import Langlands.Endoscopy.GenericIntertwining.PositiveChain
import Langlands.Endoscopy.GenericIntertwining.IntrinsicWall

/-! # Positive chains from independently realized maximal operators -/
open Filter
open scoped ValuativeRel
set_option maxHeartbeats 350000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction
attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

section Steps

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ α : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S}

open ClassicalTable SignedPermutation HarmonicAnalysis

namespace CompactModel

variable {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)} {p : LiftProduct a b w}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {m : ℕ}
    {v σ : SignedPermutation m} {r : Root m}

variable [MeasurableSpace F] [BorelSpace F]
    {U : Subgroup (RationalPoint F G.X)} {ρ : U →* ℂˣ}
    {V : Type uW} [AddCommGroup V] [Module ℂ V]

/-- A maximal coefficient computed using any realization of the integral in
the prescribed coordinates. There is no choice of continued operator here. -/
def IntegralLift.Maximal (T : C.IntegralLift) (w : Lift (datum χ) (datum ξ))
    (μ₀ : AdditiveHaarMeasure F) (π : Representation ℂ (datum χ).M V)
    (L : Whittaker.functionals U ρ ((datum χ).ind π))
    (R : Whittaker.functionals U ρ ((datum ξ).ind (w.act π))) (c : ℂ) : Prop :=
  ∃ (hs : OnTorus i (moved χ w.rep)) (ht : OnTorus i ξ)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ξ).ind (w.act π))),
    T.Integrates w hs ht μ₀ π J ∧ MaximalInput (w := w) (ρ := ρ) (V := V) ⟨π, J, L, R⟩ c

variable {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}

omit [BorelSpace F] in
theorem IntegralLift.Maximal.input {π : Representation ℂ (datum χ).M V}
    {L : Whittaker.functionals U ρ ((datum χ).ind π)}
    {R : Whittaker.functionals U ρ ((datum ξ).ind (w.act π))} {c : ℂ}
    (h : T.Maximal w μ₀ π L R c) (hs : IsSmooth π)
    {hsr : OnTorus i (moved χ w.rep)} {ht : OnTorus i ξ}
    {J : ((datum χ).ind π).IntertwiningMap ((datum ξ).ind (w.act π))}
    (hJ : T.Integrates w hsr ht μ₀ π J) :
    MaximalInput (w := w) (ρ := ρ) (V := V) ⟨π, J, L, R⟩ c := by
  obtain ⟨_, _, J', hJ', h'⟩ := h
  rw [hJ.unique hs hJ']
  exact h'

namespace PositiveStep

variable (X : PositiveStep C p Y A v σ r)
    {c : ℂ → Root m → ℂ}
    {L : ∀ z, Whittaker.functionals U ρ ((datum χ).ind (lineSource Y A z))}
    {M : ∀ z, Whittaker.functionals U ρ ((datum ψ).ind (a.act (lineSource Y A z)))}
    {R : ∀ z, Whittaker.functionals U ρ ((datum ξ).ind (w.act (lineSource Y A z)))}

omit [MeasurableSpace F] [BorelSpace F] in
theorem initial_near :
    ∀ᶠ q in TorusLine.naturals, ∀ᶠ z in 𝓝[≠] q, X.line.point z ∈ X.presentation.initial := by
  apply X.converges.mono
  intro q hq
  exact ((X.presentation.isOpen.preimage X.line.continuous).eventually_mem hq).filter_mono
    nhdsWithin_le_nhds

set_option maxHeartbeats 1200000 in
/-- On the simultaneous initial region the second continued map realizes the
maximal integral on the actual middle representation. -/
theorem integrates_second (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure F)
    (z : ℂ) (hz : X.line.point z ∈ X.presentation.initial)
    (hr : X.line.point z ∈ X.presentation.regular) :
    T.Integrates b (X.pos.torus_data p).2.2.1 (X.pos.torus_data p).2.2.2.1 μ₀
      (a.act (lineSource Y A z)) (X.presentation.second μ₀ ⟨X.line.point z, hr⟩ (X.equiv z)) := by
  have hu : moved ψ (Lift.unitShift (datum ψ)).conjugator.rep = ψ := by
    change moved ψ 1 = ψ
    simp only [moved, innerIso_one_hom, Category.comp_id]
  rw [X.presentation.second_agrees μ₀ ⟨X.line.point z, hr⟩ (X.equiv z) hz]
  exact C.integrates_returnPair (Lift.unitShift (datum ψ)).conjugator.toLift b b.unitProduct
    (centralizer_eq C.level (reverse b) ⟨X.e, X.pos.target⟩ ⟨X.t, X.pos.middle⟩) rfl rfl hu
    ⟨X.t, X.pos.middle⟩ ⟨X.e, X.pos.target⟩ μ₀ (middleRep A a)
    ⟨X.line.point z, X.presentation.right.converges hz⟩
    (((Lift.unitShift (datum ψ)).identify (a.act (lineSource Y A z))).trans (X.equiv z))
    T X.hb (X.pos.torus_data p).2.2.1 (X.pos.torus_data p).2.2.2.1

/-- The first coefficient can be proved directly on the convergence region. -/
theorem single_convergent (X : PositiveStep C p Y A (SignedPermutation.initial m) σ r)
    (step : ∀ᶠ q in TorusLine.naturals, ∀ᶠ z in 𝓝[≠] q,
      X.line.point z ∈ X.presentation.initial →
        T.Maximal w μ₀ (lineSource Y A z) (L z) (R z) (c z r)) :
    ∀ᶠ q in TorusLine.naturals, (X.family T μ₀).ChainAlong c σ L R q TorusLine.naturals := by
  filter_upwards [X.initial_near, step] with q hi hq
  apply X.single
  filter_upwards [hi, hq] with z hz h
  intro _
  exact (h hz).input ((X.family T μ₀).smooth z) ((X.family T μ₀).integral z hz)

set_option maxHeartbeats 1200000 in
/-- Adjoin a maximal coefficient on the middle action. Its target functional
is pulled back through the exact alignment for the chosen representatives. -/
theorem snoc_convergent {B : IntegralFamily T μ₀ a (lineSource Y A)}
    (previous : ∀ᶠ q in TorusLine.naturals, B.ChainAlong c v L M q TorusLine.naturals)
    (step : ∀ᶠ q in TorusLine.naturals, ∀ᶠ z in 𝓝[≠] q,
      X.line.point z ∈ X.presentation.initial →
        T.Maximal b μ₀ (a.act (lineSource Y A z)) (M z)
          (Whittaker.functionalsComap ((datum ξ).map (p.align (lineSource Y A z))) (R z)) (c z r)) :
    ∀ᶠ q in TorusLine.naturals, (X.family T μ₀).ChainAlong c σ L R q TorusLine.naturals := by
  filter_upwards [previous, X.initial_near, step] with q hprev hi hq
  apply X.snoc hprev
  filter_upwards [hi, hq] with z hz h
  intro hr
  have hs := isSmooth_comp a.levi.symm.toMonoidHom a.levi.symm.continuous
    ((X.family T μ₀).smooth z)
  exact (h hz).input hs (X.integrates_second T μ₀ z hz hr)

end PositiveStep
end CompactModel
end Steps
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct
open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe v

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
namespace ChosenLift

variable {Z : WallData i m} (b : ChosenLift Z)
    [MeasurableSpace k] [BorelSpace k] (T : Z.model.IntegralLift)
    (hsr : OnTorus i (moved Z.source b.w.rep)) (μ₀ : AdditiveHaarMeasure k)

attribute [local instance] scalarCountable

local notation "Y₀" => Subgroup.subgroupOf b.dest.N (levi Z.larger)

variable {N : Subgroup (RationalPoint k G.X)} {ρ : N →* ℂˣ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (datum Z.source).M V) (hs : IsSmooth π)
local notation "A₀" => SmoothRep.of π hs
local notation "B₀" => SmoothRep.pullback b.w.levi.symm A₀


include hsr in
/-- The intrinsic wall calculation supplies the independently realized maximal
input, with the same choice of inner Haar measure. -/
theorem maximalIntegral (ν₀ : Measure Y₀) [ν₀.IsHaarMeasure] (hν : b.InnerMass μ₀ ν₀)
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
    T.Maximal b.w μ₀ π Ω Ω' C := by
  exact ⟨hsr, b.torus, b.ambientMap π hs J,
    b.intrinsicStep T hsr μ₀ π hs ν₀ hν J hi o ω ω' Ω Ω' h h' C hC⟩

end ChosenLift
end WallData
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
