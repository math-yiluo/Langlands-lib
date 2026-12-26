import Langlands.Endoscopy.GenericIntertwining.LeviIntegral
import Langlands.Endoscopy.GenericIntertwining.PositiveValue

/-! # An entire denominator for the same-Levi entry of a positive step -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V] {M : Subgroup H}

/-- The condition in `SameLeviFamily.MeromorphicOn` for one ordered pair. -/
def LeviParabolic.MeromorphicEntry (Q Q' : LeviParabolic M) (K : Subgroup H)
    (π : ℂ → Representation ℂ M V)
    (J : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (Q'.toParabolic.ind (π z))) : Prop :=
  ∃ D : ℂ → ℂ, AnalyticOnNhd ℂ D Set.univ ∧ (∃ z, D z ≠ 0) ∧
    ∀ f : ∀ z, Q.toParabolic.sections (π z), Q.Flat K π f →
      ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (h : Fin n → ∀ z, Q'.toParabolic.sections (π z)),
        (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ (∀ i, Q'.Flat K π (h i)) ∧
        ∀ z, D z ≠ 0 → D z • J z (f z) = ∑ i, a i z • h i z

open RationalWeyl

/-- Inverse left translation preserves an entire numerator in flat sections. -/
theorem Lift.meromorphic_toLeviIntegral {P Q : Parabolic H} (w : Lift P Q)
    {K : Subgroup H} (hw : w.rep ∈ K) {π : ℂ → Representation ℂ P.M V}
    (J : ∀ z, (P.ind (π z)).IntertwiningMap (Q.ind (w.act (π z))))
    (D : ℂ → ℂ) (hd : AnalyticOnNhd ℂ D Set.univ) (hn : ∃ z, D z ≠ 0)
    (hf : ∀ f : ∀ z, P.sections (π z), Flat P K π f →
      ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (h : Fin n → ∀ z, Q.sections (w.act (π z))),
        (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧
        (∀ i, Flat Q K (fun z => w.act (π z)) (h i)) ∧
        ∀ z, D z ≠ 0 → D z • J z (f z) = ∑ i, a i z • h i z) :
    P.toLevi.MeromorphicEntry w.pullback K π (fun z => w.toLeviIntegral (J z)) := by
  refine ⟨D, hd, hn, ?_⟩
  intro f h
  obtain ⟨n, a, g, ha, hg, he⟩ := hf f (fun z y hy => h z 0 y hy)
  refine ⟨n, a, fun i z => (w.transports_pullback.conjugator.left (π z)).symm (g i z), ha, ?_, ?_⟩
  · intro i
    exact w.transports_pullback.flat_left_symm hw (π := π) (f := g i)
      (fun z t y hy => (hg i z y hy).trans (hg i t y hy).symm)
  · intro z hz
    let T : Q.sections (w.act (π z)) →ₗ[ℂ] w.pullback.toParabolic.sections (π z) :=
      (w.transports_pullback.conjugator.left (π z)).symm.toLinearEquiv.toLinearMap
    change D z • T (J z (f z)) = ∑ i, a i z • T (g i z)
    rw [← map_smul, he z hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul T _ _

end Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 650000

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
    {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    {P : Positions i s t e χ ψ ξ a.rep b.rep} {A : SmoothRep.{0,u,uV} ℂ (levi ψ)}
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ))

namespace ContinuedStep

variable (Z : C.ContinuedStep a b P A)
    {V : Type uW} [AddCommGroup V] [Module ℂ V] {π : ℂ → Representation ℂ (datum χ).M V}
    (ε : ∀ z, (a.act (π z)).Equiv (lineTwist Y A z).representation)
    (he : ∀ z, (ε z).toLinearEquiv = (ε 0).toLinearEquiv)

variable [MeasurableSpace F] (μ₀ : AdditiveHaarMeasure F)

/-- The first two factors impose simultaneous regularity. The third clears
all the output coordinates of the outer operator on every flat input. -/
def commonDenominator (z : ℂ) :=
  (Z.left.presentation.denominator.val (Y.point z) *
    Z.right.presentation.denominator.val (Y.point z)) * Z.outer.presentation.denominator.val (Y.point z)

omit [MeasurableSpace F] in
theorem denominator_ne (z : ℂ) : Z.commonDenominator Y z ≠ 0 ↔ Y.point z ∈ Z.regular := by
  simp only [commonDenominator, mul_ne_zero_iff]
  rfl

include he in
theorem levi_entry {z₀ : ℂ} (hz₀ : Y.point z₀ ∈ Z.regular)
    (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)
    (J : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z))))
    (hJ : ∀ z (hz : Y.point z ∈ Z.regular), J z = Z.total p μ₀ ⟨Y.point z, hz⟩ (ε z)) :
    (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup π
      (fun z => w.toLeviIntegral (J z)) := by
  have hl := (Y.regular_analytic Z.left.presentation.denominator).mul
    (Y.regular_analytic Z.right.presentation.denominator)
  refine w.meromorphic_toLeviIntegral hw J (Z.commonDenominator Y)
    (hl.mul (Y.regular_analytic Z.outer.presentation.denominator))
    ⟨z₀, (Z.denominator_ne Y z₀).mpr hz₀⟩ ?_
  intro f hf
  let h₀ := centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩
  let h₂ := centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩
  let u := C.lineRestriction Y h₀ A 0 (sourceMap Y ε C P 0 (f 0))
  obtain ⟨n, d, v, hv⟩ := Z.outer.presentation.polynomial u
  let T (z : ℂ) := (targetMap p Y ε μ₀ C P z).comp (C.lineRestriction Y h₂ A z).symm.toLinearMap
  let B (z : ℂ) := Z.left.presentation.denominator.val (Y.point z) *
    Z.right.presentation.denominator.val (Y.point z)
  refine ⟨n, fun j z => B z * (d j).val (Y.point z), fun j z => T z (v j),
    fun j => hl.mul (Y.regular_analytic (d j)),
    fun j => targetMap_flat p Y ε he μ₀ C P ha hb hw (v j), ?_⟩
  intro z hn
  have hz := (Z.denominator_ne Y z).mp hn
  have hr := Z.outer.operator_restrict Y Z.isOpen Z.hasPoint (z := z) hz.2 (sourceMap Y ε C P z (f z))
  have hs := sourceMap_flat Y ε he C P ha f hf z
  have hvz := hr.trans (congrArg (Z.outer.presentation.continuedOperator ⟨Y.point z, hz.2⟩) hs)
  have ht : J z (f z) = T z (Z.outer.presentation.continuedOperator ⟨Y.point z, hz.2⟩ u) := by
    rw [hJ z hz, Z.total_apply p Y ε μ₀ hz]
    refine (congrArg (targetMap p Y ε μ₀ C P z)
      ((C.lineRestriction Y h₂ A z).symm_apply_apply _).symm).trans ?_
    exact congrArg (T z) hvz
  have hp : Z.outer.presentation.numerator (Y.point z) u =
      ∑ j, (d j).val (Y.point z) • v j := hv ⟨Y.point z, Set.mem_univ _⟩
  have hd : Z.outer.presentation.denominator.val (Y.point z) ≠ 0 := hz.2
  rw [ht]
  change (B z * Z.outer.presentation.denominator.val (Y.point z)) • _ = _
  simp only [RationalOperatorContinuationData.continuedOperator, LinearMap.smul_apply,
    hp, map_smul, _root_.map_sum, smul_smul, mul_assoc, mul_inv_cancel_left₀ hd,
    Finset.smul_sum]

end ContinuedStep

namespace PositiveStep

variable {p : LiftProduct a b w}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uV} ℂ (levi χ)} {m : ℕ}
    {v σ : SignedPermutation m} {r : Root m}
    (X : PositiveStep C p Y A v σ r)
    [MeasurableSpace F] [BorelSpace F] (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure F)

/-- The continued same-Levi entry, with the same choice of extension
across the singular set as the positive Weyl operator. -/
def leviEntry (z : ℂ) := w.toLeviIntegral (X.unnormalized T μ₀ z)

theorem meromorphic_leviEntry :
    (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup (lineSource Y A)
      (X.leviEntry T μ₀) :=
  X.presentation.levi_entry p X.line X.equiv (atLiftEquiv_constant Y A a X.centralizer)
    μ₀ (X.presentation.initial_regular X.converges.exists.choose_spec) X.ha X.hb X.hw
    (X.unnormalized T μ₀) (X.unnormalized_eq T μ₀)

open QuotientIntegration WeylProductCoordinates

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]

/-- The meromorphic entry recovers the same-Levi integral on the
simultaneous initial set for one measure of the prescribed level mass. -/
theorem realizes_leviEntry :
    ∃ ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1),
      (∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν) ∧
      ν (w.leviPatch C.K.toSubgroup) = μ₀.measure (𝒪[F] : Set F) ^ inversionDimension w ∧
      ∀ z ∈ (X.family T μ₀).start, (datum χ).toLevi.Realizes w.pullback (lineSource Y A z) ν
        (X.leviEntry T μ₀ z) := by
  obtain ⟨ν, hν, hm, h⟩ := (X.family T μ₀).exists_levi_integral X.hw
  refine ⟨ν, hν, hm, fun z hz => (h z hz _).mpr ?_⟩
  exact congrArg (w.toLeviIntegral (π := lineSource Y A z))
    (X.unnormalized_eq T μ₀ z ((X.family T μ₀).regular z hz))

end PositiveStep
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
