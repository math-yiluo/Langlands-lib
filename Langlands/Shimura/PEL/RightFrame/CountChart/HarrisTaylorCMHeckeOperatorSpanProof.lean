import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMHeckeOperatorSpan
import Langlands.Shimura.PEL.HarrisCMTowerSemisimpleHeckeModel

/-! # Simultaneous spanning in the common Hecke model -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra doubleCoset)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry
open LevelHecke ScalarExtensionFixedVectors

private theorem finite_span_family {k V X : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (v : X → V) :
    ∃ t : Finset X, ∀ x, ∃ b : X → k, v x = ∑ y ∈ t, b y • v y := by
  classical
  obtain ⟨s, hs, -, hspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn k (Set.range v)
  obtain ⟨t, -, ht, heq⟩ := s.finite_toSet.exists_subset_finite_image_eq
    (f := v) (s := Set.univ) (by rw [Set.image_univ]; exact hs)
  refine ⟨ht.toFinset, fun x => ?_⟩
  have hx : v x ∈ Submodule.span k (v '' (ht.toFinset : Set X)) := by
    rw [Set.Finite.coe_toFinset, heq, hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hx
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, hb.symm⟩

/-- Equal actions in a model remain equal on the fixed subspace after both scalar
extensions, first from the number field to the completion, then along the identity. -/
private theorem transport_model_action {k M G Γ B : Type} [Field k] [Field M] [Algebra k M]
    [Group G] [TopologicalSpace G] [Group Γ] (J : Subgroup G)
    [AddCommGroup B] [Module k B] [Module (LevelHeckeAlgebra k J) B]
    [IsScalarTower k (LevelHeckeAlgebra k J) B]
    (X : Action (SmoothRep M G) Γ)
    (e : M ⊗[k] B ≃ₗ[M] fixedVectors X.V.representation J)
    (he : ∀ (a : LevelHeckeAlgebra k J) (t : M ⊗[k] B),
      e ((DistribSMul.toLinearMap k B a).baseChange M t) =
        changeCoefficientRing J (algebraMap k M) a • e t)
    (a b : LevelHeckeAlgebra k J)
    (hab : Algebra.lsmul k k B a = Algebra.lsmul k k B b) :
    fixedHeckeAction ((extendScalarsActionFunctor M Γ).obj X) J
        (changeCoefficientRing J (algebraMap k M) a) =
      fixedHeckeAction ((extendScalarsActionFunctor M Γ).obj X) J
        (changeCoefficientRing J (algebraMap k M) b) := by
  have h : fixedHeckeAction X J (changeCoefficientRing J (algebraMap k M) a) =
      fixedHeckeAction X J (changeCoefficientRing J (algebraMap k M) b) := by
    apply LinearMap.ext
    intro v
    obtain ⟨t, rfl⟩ := e.surjective v
    change changeCoefficientRing J (algebraMap k M) a • e t =
      changeCoefficientRing J (algebraMap k M) b • e t
    change DistribSMul.toLinearMap k B a = DistribSMul.toLinearMap k B b at hab
    rw [← he, ← he, hab]
  have h' := congrArg (fun u : Module.End M (fixedVectors X.V.representation J) =>
    (fixedVectorsBaseChangeEquiv M Γ X J).conj (u.baseChange M)) h
  rw [fixedHeckeAction_baseChange, fixedHeckeAction_baseChange] at h'
  have hid (u : LevelHeckeAlgebra M J) : changeCoefficientRing J (algebraMap M M) u = u := by
    apply Subtype.ext
    apply Finsupp.ext
    intro z
    rfl
  simpa only [hid] using h'

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- Use a single finite spanning family in the product of the degreewise endomorphism
spaces. It works for every coefficient place of the tower. -/
theorem cmHarrisHeckeOperatorSpan :
    CMHarrisHeckeOperatorSpanStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro hdiv N X g
  obtain ⟨_, B, _, _, _, _, hfin, -, -, hmodel⟩ :=
    cmHarrisTowerSemisimpleHeckeModel.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U hdiv
  let J := inverseOpposite U.obj
  let v : X → ∀ i : Fin N, Module.End K (B i.val) := fun x i =>
    Algebra.lsmul K K (B i.val) (doubleCoset J (g x) : LevelHeckeAlgebra K J.subgroup)
  obtain ⟨t, ht⟩ := finite_span_family (k := K) v
  refine ⟨t, fun x => ?_⟩
  obtain ⟨b, hb⟩ := ht x
  refine ⟨b, ?_⟩
  intro ℓ _ _ lam i
  obtain ⟨e, he⟩ := hmodel ℓ lam i.val
  have hi := congrFun hb i
  rw [Finset.sum_apply] at hi
  have hact : Algebra.lsmul K K (B i.val) (doubleCoset J (g x) : LevelHeckeAlgebra K J.subgroup) =
      Algebra.lsmul K K (B i.val) (∑ y ∈ t, b y •
        (doubleCoset J (g y) : LevelHeckeAlgebra K J.subgroup)) := by
    rw [map_sum]
    simp only [map_smul]
    exact hi
  have htrans := transport_model_action J.subgroup
    (cmHarrisLambdaTowerCohomology D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q ℓ ρ existence geometry hRigid lam i.val) e he _ _ hact
  simp only [changeCoefficientRing_doubleCoset, map_sum, changeCoefficientRing_smul,
    map_smul] at htrans
  exact htrans

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
