import Langlands.Representation.RealReductive.CartanChamberAnalyticSpace
import Langlands.Representation.RealReductive.RegularCartanNumerator
import Langlands.Representation.RealReductive.FullSliceSmoothCharacter
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.ZeroReductiveProjection

/-! # A common analytic space for translated Cartan numerators -/

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold Langlands.LinearLieGroup
open Filter Function Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private eqOn_of_test_integrals_eq from
  Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G))

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup}
  {π : HilbertRepresentation.{v, w} G} {Θ : R.zeroGroup → ℂ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem exists_regularRepresentative_fullSliceCharacter [μ.IsHaarMeasure]
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary) (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    ∃ (θ : G → ℂ) (ξ : Z → ℂ), EqOn θ (Θ ∘ (R.fullSliceEquiv h₀).symm) R.regularSet ∧
      HasRegularEigenfunctionGerms θ ξ := by
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let e := R.fullSliceEquiv h₀
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let f₀ (f : Test) : TestFunction R 1 := ⟨f.val, by
    rw [mem_testFunction]
    refine ⟨f.contMDiff, f.hasCompactSupport.comp_homeomorph e.toHomeomorph, fun a g => ?_⟩
    have ha := R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hR
      (h₀.symm ▸ Subgroup.mem_top (a : G)) a.property
    rw [ha, one_mul, MonoidHom.one_apply, Units.val_one, one_mul]⟩
  let op := integratedManifoldTestAction I π.action π.continuous_action ν
  have hop (f : Test) : op f = integratedOperator π μ (f₀ f) := by
    ext y
    dsimp only [op]
    rw [integratedManifoldTestAction_apply]
    exact e.toHomeomorph.measurableEmbedding.integral_map
      (μ := μ) (fun g : G => f.val g • π.action g y)
  have htrace (f : Test) :
      IsTraceClass (integratedOperator π μ (f₀ f)) ∧
        operatorTrace (integratedOperator π μ (f₀ f)) =
          ∫ g : R.zeroGroup, f.val g * Θ g ∂μ :=
    (hasTraceOn_iff_integratedOperator π μ (f₀ f) _).mp (hΘ.2.2 _ (f₀ f).property)
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit
  have hi := ((irreducibleAdmissibleCharacters A G R π.toFrechet hirr hadm).2 _ _
    (isHarishChandraModuleOf_harishChandra R π.toFrechet)).1 hR
  obtain ⟨χ, hχ⟩ := exists_hasSpecifiedInfinitesimalCharacter R _ hi
  have htc (f : Test) : IsTraceClass (op f) := hop f ▸ (htrace f).1
  obtain ⟨T, θ, hT, hrep, hgerms⟩ := R.exists_regularTraceRepresentative_with_centralGerms
    hR π hirr hunit hadm χ hχ ν htc
  refine ⟨θ, _, ?_, hgerms⟩
  have hsub : R.regularSet ⊆ Set.ofPred (IsHarishChandraRegular (G := G) I) :=
    fun _ hx => R.isHarishChandraRegular_of_isRegular hR hx
  refine eqOn_of_test_integrals_eq (E := R.lieAlgebra) ν R.isOpen_regularSet
    (hrep.1.continuousOn.mono hsub)
    (hΘ.1.comp e.symm.continuous.continuousOn fun g hg => hg) ?_
  intro f hf
  obtain ⟨hi, heq⟩ := hrep.2.2 f (hf.trans hsub)
  have hcomp :
      (fun g : R.zeroGroup => f.val (e g) * Θ (e.symm (e g))) =
        fun g : R.zeroGroup => f.val g * Θ g :=
    funext fun g => by
      rw [e.symm_apply_apply]
      rfl
  refine ⟨hi, e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr ?_, ?_⟩
  · change Integrable (fun g : R.zeroGroup => f.val (e g) * Θ (e.symm (e g))) μ
    rw [hcomp]
    exact hΘ.2.1 _ (f₀ f).property
  · calc
      _ = T f := heq.symm
      _ = ∫ g : R.zeroGroup, f.val g * Θ g ∂μ := by
        rw [hT, show integratedManifoldTestAction I π.action π.continuous_action ν f = _ from hop f]
        exact (htrace f).2
      _ = _ :=
        ((e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
          (fun g : G => f.val g * (Θ ∘ e.symm) g)).trans
          (congrArg (fun h => ∫ g, h g ∂μ) hcomp)).symm

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e𝔱" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv 𝔱)

/-- The character multiplied by the Cartan denominator, based at `g`. -/
def fullSliceCharacterNumerator (h₀ : R.zeroGroup = ⊤) (Θ : R.zeroGroup → ℂ)
    {X : H} (B : SortedWeightBasis H X) (C : WeightBasis H) (g : G) (x : 𝔱) : ℂ :=
  Complex.exp (R.cartanSliceRestrictForm 𝔱 (C.rho X) x) *
    (∏ i : B.NegativeLetterIndex,
      (1 - R.cartanSliceAdjointEigenvalue B (g * R.cartanSlice 𝔱 x) i)) *
    Θ ((R.fullSliceEquiv h₀).symm (g * R.cartanSlice 𝔱 x))

set_option maxHeartbeats 1000000 in
/-- For each Cartan, a single finite-dimensional space supplies an analytic extension of
all regular segments of each translated numerator, uniformly in the base point. -/
theorem exists_analyticSpace_fullSliceCharacter [μ.IsHaarMeasure]
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {X : H} (hX : IsRealRegular H X)
    (B : SortedWeightBasis H X) (C : WeightBasis H) :
    ∃ S : Submodule ℂ (𝔱 → ℂ), FiniteDimensional ℂ S ∧
      (∀ f ∈ S, AnalyticOnNhd ℝ f univ) ∧
      ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) → R.IsRegular g →
        ∃ f ∈ S, ∀ x : 𝔱,
          (∀ t ∈ Icc (0 : ℝ) 1, R.IsRegular (g * R.cartanSlice 𝔱 (t • x))) →
          f x = R.fullSliceCharacterNumerator h₀ Θ B C g x := by
  let : T2Space G := R.t2Space
  obtain ⟨θ, ξ, heq, hgerms⟩ := R.exists_regularRepresentative_fullSliceCharacter hR h₀ hirr hunit hΘ
  let hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱
  let : Finite (rootReflectionGroup H) := hC.finite_rootReflectionGroup
  let : Fintype (rootReflectionGroup H) := Fintype.ofFinite _
  obtain ⟨S, hfd, hana, hsol⟩ := exists_analyticSpace_of_cartanRadialEquations
    (E := R.lieAlgebra) (F := 𝔱) (G := G) B hC hX (C.rho X)
    (R.cartanSlice 𝔱) (R.contMDiff_cartanSlice 𝔱) (R.cartanSlice_zero 𝔱)
    (R.cartanSlice_add 𝔱 h𝔱) e𝔱 (R.baseChange_sliceTangent_cartanSlice 𝔱)
    (cartanSliceWeylAction e𝔱) (exists_cartanRadialSymbol_of_weylInvariant hC hX B C e𝔱) ξ
  refine ⟨S, hfd, hana, ?_⟩
  intro g hfix _
  let V := {x : 𝔱 | R.IsRegular (g * R.cartanSlice 𝔱 x)}
  have hV : IsOpen V := R.isOpen_regularSet.preimage
    (continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous)
  obtain ⟨a, hbase, ha, hH, hw⟩ := R.exists_cartanSliceTwist_of_regular 𝔱 B h𝔱 g
    (R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix) (V := V) (fun _ hx => hx)
  have hbase' : a = R.cartanSliceAdjointEigenvalue B g := by
    funext i
    apply smul_left_injective ℂ (B.b.ne_zero i)
    exact (hbase i).symm.trans
      (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱 hfix B i)
  subst a
  obtain ⟨f, hf, heval⟩ := hsol g _ hV ha (fun x _ => hH x) (fun x _ => hw x) θ
    (fun _ hx => hgerms _ (R.isHarishChandraRegular_of_isRegular hR hx))
  refine ⟨f, hf, ?_⟩
  intro x hx
  have hx' : R.IsRegular (g * R.cartanSlice 𝔱 x) := by simpa using hx 1 (by simp)
  rw [heval x hx, heq hx', fullSliceCharacterNumerator]
  simp only [R.cartanSliceAdjointEigenvalue_mul_cartanSlice B h𝔱 hfix]
  rfl

end Langlands.RealReductive.RealReductiveGroup
