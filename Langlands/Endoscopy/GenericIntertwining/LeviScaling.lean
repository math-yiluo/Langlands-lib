import Langlands.Endoscopy.GenericIntertwining.ResidualRegular
import Langlands.Endoscopy.GenericIntertwining.WeylDecompositionProof
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueProof

/-! # Comparing the Weyl family with a meromorphic same-Levi integral -/

open Filter Topology MeasureTheory
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

universe u v

namespace RationalWeyl

section General

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {P Q : Parabolic H} {w : Lift P Q} {K : Subgroup H}
    {π : ℂ → Representation ℂ P.M V} {S : Set (LeviParabolic P.M)}
    {L : ∀ z, SameLeviFamily P.M (π z)}

/-- A denominator for the same-Levi pair also works after the Weyl translation.
In the compact picture the translated flat sections remain constant. -/
theorem levi_quotients (hw : w.rep ∈ K) (hs : P.toLevi ∈ S) (ht : w.pullback ∈ S)
    (hL : SameLeviFamily.MeromorphicOn K S π L) :
    ∃ d : ℂ → ℂ, (∀ q, ∀ᶠ z in 𝓝[≠] q, d z ≠ 0) ∧
      CompactQuotients K (S := fun z => d z ≠ 0)
        (fun z _ => w.normalizedOperator (π z) (L z) 1) := by
  obtain ⟨d, hd, ⟨t, ht₀⟩, h⟩ := hL P.toLevi hs w.pullback ht
  refine ⟨d, ?_, ?_⟩
  · intro q
    by_contra hh
    have hf : ∃ᶠ z in 𝓝[≠] q, d z = 0 := hh
    exact ht₀ (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) t)
  intro f hf l
  obtain ⟨n, a, g, ha, hg, he⟩ := h f (fun z z' x hx => (hf z x hx).trans (hf z' x hx).symm)
  let v (i : Fin n) := Q.restrictTo K (w.act (π 0))
    (w.transports_pullback.left (π 0) 1 (g i 0))
  refine ⟨fun z => ∑ i, a i z * l (v i), d, ?_, hd, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ => (ha i z hz).mul analyticAt_const
  intro z hz
  refine ⟨hz, ?_⟩
  have eq (i : Fin n) : Q.restrictTo K (w.act (π z))
      (w.transports_pullback.left (π z) 1 (g i z)) = v i := by
    funext k
    exact congrArg (fun y => (1 : ℂ) • y)
      (hg i z 0 _ (K.mul_mem (K.inv_mem hw) k.property))
  have hm : d z • Q.restrictTo K (w.act (π z))
      (w.normalizedOperator (π z) (L z) 1 (f z)) = ∑ i, a i z • v i := by
    change d z • Q.restrictTo K (w.act (π z))
      (w.transports_pullback.left (π z) 1 (L z P.toLevi w.pullback (f z))) = _
    rw [← map_smul, ← map_smul, he z hz, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, eq i]
  simpa only [map_smul, map_sum, smul_eq_mul] using congrArg l hm

/-- Move the scalar of the same-Levi operator through the left translation. -/
theorem normalized_smul {σ : Representation ℂ P.M V} (R J : SameLeviFamily P.M σ) (κ a : ℂ)
    (h : R P.toLevi w.pullback = a • J P.toLevi w.pullback)
    (f : P.sections σ) :
    w.normalizedOperator σ R κ f = (κ * a) • w.normalizedOperator σ J 1 f := by
  unfold Lift.normalizedOperator Lift.Transports.normalized Lift.Transports.left
  rw [h, one_smul]
  let T := (w.transports_pullback.conjugator.left σ).toIntertwiningMap
  change κ • T (a • J P.toLevi w.pullback f) = (κ * a) • T (J P.toLevi w.pullback f)
  rw [map_smul, mul_smul]

end General
end RationalWeyl

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open MeasureTheory

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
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

open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
attribute [local instance] quotientFieldCountable

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]


namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {w : Lift (datum χ) (datum ψ)} {π : ℂ → Representation ℂ (datum χ).M V}
    {S₀ : Set (LeviParabolic (datum χ).M)} {L : ∀ z, SameLeviFamily (datum χ).M (π z)}
    (X : IntegralFamily T μ₀ w π)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]

/-- The input on the same-Levi side consists of the meromorphic family and
its integral formula on an accumulating part of the initial region. -/
structure LeviPresentation (S₀ : Set (LeviParabolic (datum χ).M))
    (L : ∀ z, SameLeviFamily (datum χ).M (π z))
    (ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)) : Prop where
  compact : w.rep ∈ C.K
  source : (datum χ).toLevi ∈ S₀
  target : w.pullback ∈ S₀
  meromorphic : SameLeviFamily.MeromorphicOn C.K.toSubgroup S₀ π L
  mass : QuotientMass w C.K μ₀ (ν.map w.transports_pullback.quotient)
  measurable : Measurable w.transports_pullback.quotient
  overlap : ∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s, z ∈ X.start ∧
    (datum χ).toLevi.Realizes w.pullback (π z) ν (L z (datum χ).toLevi w.pullback)

variable {X} {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}

/-- Eventual decomposition at every parameter, even if the two presentations
choose different denominators. -/
theorem LeviPresentation.decomposition (H : X.LeviPresentation S₀ L ν) (q : ℂ) :
    ∀ᶠ z in 𝓝[≠] q, ∀ hz : X.domain z,
      X.J z hz = w.normalizedOperator (π z) (L z) 1 := by
  obtain ⟨d, hd, hL⟩ := levi_quotients H.compact H.source H.target H.meromorphic
  obtain ⟨s, hs⟩ := H.overlap
  filter_upwards [hd q] with z hz
  intro h
  refine X.quotients.eq_of_overlap hL (C.iwasawa ψ) X.lifts (s := s) ?_ z h hz
  refine (hs.and_eventually (hd s)).mono ?_
  rintro t ⟨⟨ht, hJ⟩, hdt⟩
  refine ⟨X.regular t ht, hdt, ?_⟩
  have h₀ := (T.integrates_iff_realizes w X.source X.target μ₀ (π t) _ _ H.mass).mp (X.integral t ht)
  exact weylDecomposition w w.pullback w.transports_pullback (π t) (levi_isClosed χ)
    (X.smooth t) _ ν ⟨H.measurable, rfl⟩ _ _ h₀ hJ

/-- On the Weyl side the rescaling factor is the correction times the
inverse same-Levi normalizer. -/
theorem LeviPresentation.regularScaling (H : X.LeviPresentation S₀ L ν)
    (R : ∀ z, SameLeviFamily (datum χ).M (π z)) (κ r ratio : ℂ → ℂ)
    (hκ : AnalyticAt ℂ κ 0)
    (ha : ∀ f : ∀ z, (datum χ).sections (π z), Flat (datum χ) C.K.toSubgroup π f →
      ∀ (x : RationalPoint k G.X) (l : Module.Dual ℂ V), AnalyticAt ℂ (fun z =>
        l (w.pullback.toParabolic.eval (π z) (R z (datum χ).toLevi w.pullback (f z)) x)) 0)
    (hR : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      R z (datum χ).toLevi w.pullback = (r z)⁻¹ • L z (datum χ).toLevi w.pullback)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), κ z * (r z)⁻¹ = ratio z) :
    w.RegularScaling C.K.toSubgroup π X.domain X.J ratio R κ := by
  refine ⟨hκ, ha, ?_⟩
  filter_upwards [H.decomposition 0, hR, hr] with z hz he hs
  intro h f
  rw [hz h, ← hs]
  exact normalized_smul (R z) (L z) _ _ he f

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
