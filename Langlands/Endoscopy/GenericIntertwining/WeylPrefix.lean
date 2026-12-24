import Langlands.Endoscopy.GenericIntertwining.LineComparison

/-! # Analytic quotients for a first factor and a composite Weyl operator -/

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

variable {V : Type uW} [AddCommGroup V] [Module ℂ V]

section Integrals

open HarmonicAnalysis.SmoothWeakIntegral

variable [MeasurableSpace F] {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}
    {π : ℂ → Representation ℂ (datum χ).M V}

/-- The original integrals on one region and the operator on its regular
locus, with scalar quotients after compact restriction. -/
structure IntegralFamily (T : C.IntegralLift) (μ₀ : AdditiveHaarMeasure F)
    (a : Lift (datum χ) (datum ψ)) (π : ℂ → Representation ℂ (datum χ).M V) where
  source : OnTorus i (moved χ a.rep)
  target : OnTorus i ψ
  start : Set ℂ
  domain : ℂ → Prop
  regular : ∀ z ∈ start, domain z
  J : ∀ z, domain z → ((datum χ).ind (π z)).IntertwiningMap ((datum ψ).ind (a.act (π z)))
  quotients : CompactQuotients C.K.toSubgroup J
  lifts : ∀ z (v : (datum χ).sections (π z)), ∃ f : ∀ t, (datum χ).sections (π t),
    Flat (datum χ) C.K.toSubgroup π f ∧ f z = v
  smooth : ∀ z, IsSmooth (π z)
  integral : ∀ z (hz : z ∈ start), T.Integrates a source target μ₀ (π z) (J z (regular z hz))

private theorem cofinal (H : Type*) [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] (K : OpenSubgroup H) :
    ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ L ≤ K := by
  obtain ⟨S, hS, hs⟩ := exists_compact_mem_nhds (1 : H)
  obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean _
    (inter_mem hs (K.isOpen.mem_nhds K.one_mem))
  exact ⟨L, hS.of_isClosed_subset L.isClosed (fun _ h => (hL h).1), fun _ h => (hL h).2⟩

theorem IntegralLift.Integrates.unique {hχ : OnTorus i (moved χ a.rep)} {hψ : OnTorus i ψ}
    {σ : Representation ℂ (datum χ).M V} (hσ : IsSmooth σ)
    {J J' : ((datum χ).ind σ).IntertwiningMap ((datum ψ).ind (a.act σ))}
    (h : T.Integrates a hχ hψ μ₀ σ J) (h' : T.Integrates a hχ hψ μ₀ σ J') : J = J' := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply C.sections_ext ψ
  intro k _
  exact HasIntegral.unique (cofinal (levi χ)) hσ (h f k) (h' f k)

/-- Two presentations of the same Weyl integral may use different middle
Levis. It suffices that the original integral regions overlap at accumulating points. -/
theorem IntegralFamily.eq_of_overlap (X X' : IntegralFamily T μ₀ a π) {s₀ : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] s₀, z ∈ X.start ∧ z ∈ X'.start)
    (z : ℂ) (hz : X.domain z) (hz' : X'.domain z) : X.J z hz = X'.J z hz' := by
  refine X.quotients.eq_of_overlap X'.quotients (C.iwasawa ψ) X.lifts (s := s₀) ?_ z hz hz'
  exact h.mono fun t ht => ⟨X.regular t ht.1, X'.regular t ht.2,
    (X.integral t ht.1).unique (X.smooth t) (X'.integral t ht.2)⟩

end Integrals

namespace ContinuedStep

variable (Z : C.ContinuedStep a b P A)
    {π : ℂ → Representation ℂ (datum χ).M V}
    (ε : ∀ z, (a.act (π z)).Equiv (lineTwist Y A z).representation)
    (he : ∀ z, (ε z).toLinearEquiv = (ε 0).toLinearEquiv)

variable [MeasurableSpace F] (μ₀ : AdditiveHaarMeasure F)

/-- The first factor in its original inducing model tested at a compact argument. -/
private theorem first_eval {z : ℂ} (hz : Y.point z ∈ Z.regular)
    (v : (datum χ).sections (π z)) (k : C.K) :
    (datum ψ).eval (a.act (π z)) (Z.first μ₀ ⟨Y.point z, hz⟩ (ε z) v) k.val =
      ((μ₀.measure (𝒪[F] : Set F) ^ inversionDimension a).toReal : ℂ) •
        (ε z).toLinearEquiv.symm (Induction.eval _ _
          (Z.left.operator Z.isOpen Z.hasPoint ⟨Y.point z, hz.1.1⟩ (sourceMap Y ε C P z v)) k.val) := by
  have ht := a.fromStandard_eval (π := π z) (A := lineTwist Y A z)
    (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩))
    (radical_isClosed _)
    (fun x => by simpa only [constantPoint_self] using! Dynamic.mem_parabolic_conj χ a.rep (x := x))
    (fun x => by simpa only [constantPoint_self] using! Dynamic.mem_unipotent_conj χ a.rep (x := x))
    (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive)
    (DynamicOppositeCanonicalScalar.radical_unimodular ψ C.level.reductive) (ε z)
    (Z.left.operator Z.isOpen Z.hasPoint ⟨Y.point z, hz.1.1⟩) v k.val
  exact congrArg (fun y => ((μ₀.measure (𝒪[F] : Set F) ^ inversionDimension a).toReal : ℂ) • y) ht

include he in
/-- The first factor has analytic quotients in the original compact model. -/
theorem first_quotients (ha : a.rep ∈ C.K) :
    CompactQuotients C.K.toSubgroup (S := fun z => Y.point z ∈ Z.regular)
      (fun z hz => Z.first μ₀ ⟨Y.point z, hz⟩ (ε z)) := by
  intro f hf
  let h₀ := centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩
  let u := C.lineRestriction Y h₀ A 0 (sourceMap Y ε C P 0 (f 0))
  let c : ℂ := (μ₀.measure (𝒪[F] : Set F) ^ inversionDimension a).toReal
  let ev (k : C.K) : CompactInductionPicture (commonDecomposition ψ ψ rfl) C.K A →ₗ[ℂ] A :=
    { toFun := fun v => Induction.eval _ _ v k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : CompactInductionPicture (commonDecomposition ψ ψ rfl) C.K A →ₗ[ℂ] (C.K.toSubgroup → V) :=
    LinearMap.pi (fun k => c • (ε 0).toLinearEquiv.symm.toLinearMap.comp (ev k))
  refine Y.analyticQuotient Z.left.presentation (E := fun z => Y.point z ∈ Z.regular)
    (fun _ hz => hz.1.1) u T _ ?_
  intro z hz
  have hr := Z.left.operator_restrict Y Z.isOpen Z.hasPoint (z := z) hz.1.1 (sourceMap Y ε C P z (f z))
  have hs := sourceMap_flat Y ε he C P ha f hf z
  have hv := hr.trans (congrArg (Z.left.presentation.continuedOperator ⟨Y.point z, hz.1.1⟩) hs)
  refine Eq.trans ?_ (congrArg T hv)
  funext k
  refine (Z.first_eval Y ε μ₀ hz (f z) k).trans ?_
  let v := Z.left.operator Z.isOpen Z.hasPoint ⟨Y.point z, hz.1.1⟩ (sourceMap Y ε C P z (f z))
  exact congrArg (fun e : V ≃ₗ[ℂ] A => c • e.symm (Induction.eval _ _ v k.val)) (he z)

include he in
/-- The full operator has analytic quotients including the correction
for the discrepancy between the composite and chosen representatives. -/
theorem total_quotients (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K) :
    CompactQuotients C.K.toSubgroup (S := fun z => Y.point z ∈ Z.regular)
      (fun z hz => Z.total p μ₀ ⟨Y.point z, hz⟩ (ε z)) := by
  intro f hf
  let h₀ := centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩
  let h₂ := centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩
  let u := C.lineRestriction Y h₀ A 0 (sourceMap Y ε C P 0 (f 0))
  let L z := (datum ξ).restrictTo C.K.toSubgroup (w.act (π z))
  let T (z : ℂ) := (L z).comp ((targetMap p Y ε μ₀ C P z).comp (C.lineRestriction Y h₂ A z).symm.toLinearMap)
  refine Y.analyticQuotient Z.outer.presentation (E := fun z => Y.point z ∈ Z.regular)
    (fun _ hz => hz.2) u (T 0) _ ?_
  intro z hz
  have hr := Z.outer.operator_restrict Y Z.isOpen Z.hasPoint (z := z) hz.2 (sourceMap Y ε C P z (f z))
  have hs := sourceMap_flat Y ε he C P ha f hf z
  have hv := hr.trans (congrArg (Z.outer.presentation.continuedOperator ⟨Y.point z, hz.2⟩) hs)
  have ht (v) : T z v = T 0 v := funext fun k => targetMap_flat p Y ε he μ₀ C P ha hb hw v z k.val k.property
  refine Eq.trans ?_ ((congrArg (T z) hv).trans (ht _))
  let v := Z.outer.operator Z.isOpen Z.hasPoint ⟨Y.point z, hz.2⟩ (sourceMap Y ε C P z (f z))
  have hx := congrArg (targetMap p Y ε μ₀ C P z) ((C.lineRestriction Y h₂ A z).symm_apply_apply v).symm
  exact congrArg (L z) ((Z.total_apply p Y ε μ₀ hz (f z)).trans hx)

variable [BorelSpace F] (T : C.IntegralLift)
    (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)

/-- The first factor with the original Haar measure and the regular continuation. -/
def firstFamily : IntegralFamily T μ₀ a π where
  source := ⟨s, P.source⟩
  target := ⟨t, P.middle⟩
  start := {z | Y.point z ∈ Z.initial}
  domain := fun z => Y.point z ∈ Z.regular
  regular := fun _ h => Z.initial_regular h
  J := fun z hz => Z.first μ₀ ⟨Y.point z, hz⟩ (ε z)
  quotients := Z.first_quotients Y ε he μ₀ ha
  lifts := flat_lift Y ε he C P ha
  smooth := fun z => a.smooth_of_equiv (ε z) (lineTwist Y A z).isSmooth
  integral := by
    intro z hz
    rw [Z.first_agrees μ₀ ⟨Y.point z, Z.initial_regular hz⟩ (ε z) hz]
    exact C.integrates_weylPair a ⟨s, P.source⟩ ⟨t, P.middle⟩ μ₀ A ⟨Y.point z, Z.left.converges hz⟩ (ε z) T

/-- The full operator as a presentation of the original Weyl integral. -/
def totalFamily : IntegralFamily T μ₀ w π where
  source := (P.torus_data p).2.2.2.2
  target := (P.torus_data p).2.2.2.1
  start := {z | Y.point z ∈ Z.initial}
  domain := fun z => Y.point z ∈ Z.regular
  regular := fun _ h => Z.initial_regular h
  J := fun z hz => Z.total p μ₀ ⟨Y.point z, hz⟩ (ε z)
  quotients := Z.total_quotients p Y ε he μ₀ ha hb hw
  lifts := flat_lift Y ε he C P ha
  smooth := fun z => a.smooth_of_equiv (ε z) (lineTwist Y A z).isSmooth
  integral := by
    intro z hz
    rw [Z.total_agrees p μ₀ ⟨Y.point z, Z.initial_regular hz⟩ (ε z) hz]
    exact C.integrates_returnPair a b p
      (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) rfl
      (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) rfl
      ⟨s, P.source⟩ ⟨e, P.target⟩ μ₀ A ⟨Y.point z, Z.outer.converges hz⟩ (ε z)
      T hb (P.torus_data p).2.2.2.2 (P.torus_data p).2.2.2.1

end ContinuedStep
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
