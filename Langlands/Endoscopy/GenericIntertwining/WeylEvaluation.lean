import Langlands.Endoscopy.GenericIntertwining.WeylLine
import Langlands.Endoscopy.GenericIntertwining.CompactTesting
import Langlands.Endoscopy.GenericIntertwining.BlockReduction
import Langlands.Endoscopy.GenericIntertwining.NormalizedRegularityProof

/-! # Analytic Jacquet evaluation of normalized Weyl operators -/

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 650000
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

/-- On a fixed input the regular values of a rational family lie in
the finite span of the vectors of the polynomial numerator. -/
theorem continued_span {L : Type*} [Group L] [TopologicalSpace L]
    {I : Type*} {ν : I → (L →* ℝ≥0ˣ)}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {D : Set (unramifiedCharacters ν)} {A : D → V →ₗ[ℂ] W}
    (r : RationalOperatorContinuationData D A) (u : V) :
    ∃ (n : ℕ) (v : Fin n → W), ∀ x : r.regularRegion, ∃ c : Fin n → ℂ,
      r.continuedOperator x u = ∑ j, c j • v j := by
  obtain ⟨n, d, v, hv⟩ := r.polynomial u
  refine ⟨n, v, fun x => ⟨fun j => (r.denominator.val x.val)⁻¹ * (d j).val x.val, ?_⟩⟩
  have hn : r.numerator x.val u = ∑ j, (d j).val x.val • v j := hv ⟨x.val, Set.mem_univ _⟩
  simp only [RationalOperatorContinuationData.continuedOperator, LinearMap.smul_apply,
    hn, Finset.smul_sum, mul_smul]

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

include he in
/-- The regular values on a flat input lie in one finite span of flat targets. -/
theorem total_span (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)
    (f : ∀ z, (datum χ).sections (π z)) (hf : Flat (datum χ) C.K.toSubgroup π f) :
    ∃ (n : ℕ) (g : Fin n → ∀ z, (datum ξ).sections (w.act (π z))),
      (∀ j, Flat (datum ξ) C.K.toSubgroup (fun z => w.act (π z)) (g j)) ∧
      ∀ z (hz : Y.point z ∈ Z.regular), ∃ c : Fin n → ℂ,
        Z.total p μ₀ ⟨Y.point z, hz⟩ (ε z) (f z) = ∑ j, c j • g j z := by
  let h₀ := centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩
  let h₂ := centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩
  let u := C.lineRestriction Y h₀ A 0 (sourceMap Y ε C P 0 (f 0))
  obtain ⟨n, v, hv⟩ := continued_span Z.outer.presentation u
  let T (z : ℂ) := (targetMap p Y ε μ₀ C P z).comp (C.lineRestriction Y h₂ A z).symm.toLinearMap
  refine ⟨n, fun j z => T z (v j), fun j => targetMap_flat p Y ε he μ₀ C P ha hb hw (v j), ?_⟩
  intro z hz
  obtain ⟨c, hc⟩ := hv ⟨Y.point z, hz.2⟩
  have hr := Z.outer.operator_restrict Y Z.isOpen Z.hasPoint (z := z) hz.2 (sourceMap Y ε C P z (f z))
  have hs := sourceMap_flat Y ε he C P ha f hf z
  have hvz := hr.trans ((congrArg (Z.outer.presentation.continuedOperator ⟨Y.point z, hz.2⟩) hs).trans hc)
  refine ⟨c, (Z.total_apply p Y ε μ₀ hz (f z)).trans ?_⟩
  refine (congrArg (targetMap p Y ε μ₀ C P z)
    ((C.lineRestriction Y h₂ A z).symm_apply_apply _).symm).trans ?_
  exact (congrArg (T z) hvz).trans (by simp only [_root_.map_sum, map_smul])

variable {z₀ : ℂ} (hz₀ : Y.point z₀ ∈ Z.regular)
    (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)
    {U : Subgroup (RationalPoint F G.X)} {χU : U →* ℂˣ} {c c' : JacquetCell U}
    {ω ω' : Module.Dual ℂ V}
    {Ω : ∀ z, Whittaker.functionals U χU ((datum χ).ind (π z))}
    {Ωw : ∀ z, Whittaker.functionals U χU ((datum ξ).ind (w.act (π z)))}
    {D B B' : Set ℂ}
    (hΩ : c.Continues χU (datum χ) C.K.toSubgroup π ω Ω D B)
    (hΩw : c'.Continues χU (datum ξ) C.K.toSubgroup (fun z => w.act (π z)) ω' Ωw D B')
    {J : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}
    (hJ : ∀ z (hz : Y.point z ∈ Z.regular), J z = Z.total p μ₀ ⟨Y.point z, hz⟩ (ε z))

include he hz₀ ha hb hw hΩw hJ in
/-- Analyticity at zero for a rescaled operator. The relation to the
unnormalized operator is only required off zero, with no regularity
assumed for the rescaling function. -/
theorem analyticAt_rescaled
    {R : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}
    {r : ℂ → ℂ}
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v : (datum χ).sections (π z), R z v = r z • J z v)
    (f : ∀ z, (datum χ).sections (π z)) (hf : Flat (datum χ) C.K.toSubgroup π f)
    (hr : ∀ (k : C.K) (l : Module.Dual ℂ V), AnalyticAt ℂ
      (fun z => l ((datum ξ).eval (w.act (π z)) (R z (f z)) k.val)) 0) :
    AnalyticAt ℂ (fun z => (Ωw z).val (R z (f z))) 0 := by
  obtain ⟨n, g, hg, hspan⟩ := Z.total_span p Y ε he μ₀ ha hb hw f hf
  refine (datum ξ).analyticAt_of_flat_span C.K.toSubgroup (fun z => w.act (π z))
    hΩw.iwasawa (fun z => (Ωw z).val) (fun u hu => hΩw.analytic u hu 0 hΩw.zero)
    hΩw.lifts (fun z => R z (f z)) hr g hg ?_
  filter_upwards [Z.eventually_regular Y hz₀ 0, hn] with z hz h
  obtain ⟨d, hd⟩ := hspan z hz
  refine ⟨fun j => r z * d j, (h (f z)).trans ?_⟩
  rw [hJ z hz, hd, Finset.smul_sum]
  simp only [mul_smul]

/-- Build the analytic inputs for specialization from Jacquet continuation
on both sides and scalar regularity for the same-Levi normalized operator. -/
def normalizedEvaluations (R : ∀ z, SameLeviFamily (datum χ).M (π z)) (κ : ℂ → ℂ)
    (hκ : AnalyticAt ℂ κ 0)
    (hR : ∀ f : ∀ z, (datum χ).sections (π z), Flat (datum χ) C.K.toSubgroup π f →
      ∀ (x : RationalPoint F G.X) (l : Module.Dual ℂ V), AnalyticAt ℂ (fun z =>
        l (w.pullback.toParabolic.eval (π z) (R z (datum χ).toLevi w.pullback (f z)) x)) 0)
    {r : ℂ → ℂ}
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v : (datum χ).sections (π z),
      w.normalizedOperator (π z) (R z) (κ z) v = r z • J z v) :
    w.LineEvaluations π J (fun z => w.normalizedOperator (π z) (R z) (κ z)) where
  U := U
  χ := χU
  K := C.K.toSubgroup
  cell := c
  ω := ω
  Ω := Ω
  Ωw := Ωw
  S := D
  A := B
  source := hΩ
  mero := Z.total_meromorphic p Y ε he μ₀ hz₀ ha hb hw (fun z => (Ωw z).val)
    (fun g hg => (hΩw.analytic g hg).meromorphicOn) J hJ
  regular := by
    intro f hf
    refine (Z.analyticAt_rescaled p Y ε he μ₀ hz₀ ha hb hw hΩw hJ
      (R := fun z => w.normalizedOperator (π z) (R z) (κ z)) (r := r) hn f hf ?_).continuousAt
    intro k l
    exact normalizedRegularity C.K.toSubgroup w π R κ 0 hκ
      (fun g hg => hR g (fun z => hg z 0)) f
      (fun z z' x hx => (hf z x hx).trans (hf z' x hx).symm) k.val l

end ContinuedStep
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
