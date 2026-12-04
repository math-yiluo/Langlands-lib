import Langlands.Automorphic.DivisionZetaTraceCoordinates
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationStatement
import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A product test near the archimedean identity -/

noncomputable section

open CategoryTheory NumberField Filter Topology
open scoped CategoryTheory.MonObj InnerProductSpace TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RankinSelbergGlobal Langlands.GroupScheme
open NumberField.InfinitePlace.Completion

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation "d" => Module.finrank F A
local notation "b" => Module.finBasis F A
local notation "G" => FiniteAlgebraUnits.groupScheme b
local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gi" v:max => InfinitePlaceGroupPoints F G v

/-- The scalar basis coordinates of a local infinite group point, viewed as an algebra tensor. -/
def infiniteBasisCoordinates (v : NumberField.InfinitePlace F) (x : Gi v) : Fin d → v.Completion :=
  ((b).baseChange v.Completion).equivFun
    (FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of F v.Completion) x).val

omit [NumberField F] in
private theorem infiniteBasisCoordinates_openEmbedding (v : NumberField.InfinitePlace F) :
    IsOpenEmbedding (infiniteBasisCoordinates F A v) := by
  let Bv := v.Completion ⊗[F] A
  let : TopologicalSpace Bv := moduleTopology v.Completion Bv
  let : IsModuleTopology v.Completion Bv := ⟨rfl⟩
  let : ContinuousAdd Bv := IsModuleTopology.toContinuousAdd v.Completion Bv
  let c : Gi v ≃ₜ* Bvˣ := FiniteAlgebraUnits.affinePointsContinuousEquiv b
  let β := ((b).baseChange v.Completion).equivFun
  let e : Bv ≃ₜ (Fin d → v.Completion) :=
    { toEquiv := β.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap β.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap β.symm.toLinearMap }
  exact e.isOpenEmbedding.comp
    ((BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := v.Completion) (A := Bv)).comp
      c.toHomeomorph.isOpenEmbedding)

/-- The scalar rows for Schwartz tests at real places. -/
def realInfiniteBasisCoordinates (v : RP) (x : Gi v.val) : Fin d → ℝ :=
  fun j => ringEquivRealOfIsReal v.property (infiniteBasisCoordinates F A v.val x j)

/-- The scalar rows for Schwartz tests at complex places. -/
def complexInfiniteBasisCoordinates (v : CP) (x : Gi v.val) : Fin d → ℂ :=
  fun j => ringEquivComplexOfIsComplex v.property (infiniteBasisCoordinates F A v.val x j)

omit [NumberField F] in
private theorem realInfiniteBasisCoordinates_openEmbedding (v : RP) :
    IsOpenEmbedding (realInfiniteBasisCoordinates F A v) :=
  (IsOpenEmbedding.piMap (fun _ : Fin d => (isometryEquivRealOfIsReal v.property).toHomeomorph.isOpenEmbedding)).comp
    (infiniteBasisCoordinates_openEmbedding F A v.val)

omit [NumberField F] in
private theorem complexInfiniteBasisCoordinates_openEmbedding (v : CP) :
    IsOpenEmbedding (complexInfiniteBasisCoordinates F A v) :=
  (IsOpenEmbedding.piMap (fun _ : Fin d => (isometryEquivComplexOfIsComplex v.property).toHomeomorph.isOpenEmbedding)).comp
    (infiniteBasisCoordinates_openEmbedding F A v.val)

/-- The product of the chosen Schwartz tests on the infinite group. -/
def infiniteZetaTestProduct (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ)
    (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ) (a : G∞) : ℂ :=
  (∏ v, ΦR v (realInfiniteBasisCoordinates F A v (InfiniteAdelicGroupPoints.atPlace F G v.val a))) *
    ∏ v, ΦC v (complexInfiniteBasisCoordinates F A v (InfiniteAdelicGroupPoints.atPlace F G v.val a))

theorem continuous_infiniteZetaTestProduct (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ)
    (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ) :
    Continuous (infiniteZetaTestProduct F A ΦR ΦC) := by
  unfold infiniteZetaTestProduct
  apply Continuous.mul
  · exact continuous_finsetProd _ fun v _ => (ΦR v).continuous.comp
      ((realInfiniteBasisCoordinates_openEmbedding F A v).continuous.comp
        (InfiniteAdelicGroupPoints.atPlace F G v.val).continuous)
  · exact continuous_finsetProd _ fun v _ => (ΦC v).continuous.comp
      ((complexInfiniteBasisCoordinates_openEmbedding F A v).continuous.comp
        (InfiniteAdelicGroupPoints.atPlace F G v.val).continuous)

private theorem exists_chartBump {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : X → E) (hc : IsOpenEmbedding c) (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ φ : SchwartzMap E ℂ, φ (c x) = 1 ∧ (∀ y, ∃ t : ℝ, 0 ≤ t ∧ φ y = (t : ℂ)) ∧
      ∀ y, φ (c y) ≠ 0 → y ∈ U := by
  have ho : IsOpen (c '' U) := hc.isOpenMap _ hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (Set.mem_image_of_mem c hx))
  let β : ContDiffBump (c x) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let g : E → ℂ := Complex.ofReal ∘ β
  have hg : HasCompactSupport g := β.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ := hg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp β.contDiff)
  refine ⟨φ, ?_, fun y => ⟨β y, β.nonneg, rfl⟩, ?_⟩
  · change (β (c x) : ℂ) = 1
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), Complex.ofReal_one]
  · intro y hy
    have hβ : c y ∈ Function.support β := fun h => hy (by change ((β (c y) : ℝ) : ℂ) = 0; simp [h])
    rw [β.support_eq] at hβ
    have hy' : c y ∈ c '' U := hball (Metric.ball_subset_ball (by dsimp [β]; linarith) hβ)
    obtain ⟨z, hz, he⟩ := hy'
    exact hc.injective he ▸ hz

/-- An archimedean coefficient of value one at identity admits an archimedean product
test of value one there, with nonnegative real values and support in its positive-real locus. -/
theorem exists_infiniteZetaTestProduct (α : G∞ → ℂ) (hα : Continuous α) (hα₁ : α 1 = 1) :
    ∃ (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ) (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ),
      let archTest := infiniteZetaTestProduct F A ΦR ΦC
      archTest 1 = 1 ∧ (∀ a, ∃ t : ℝ, 0 ≤ t ∧ archTest a = (t : ℂ)) ∧
      ∀ a, archTest a ≠ 0 → 0 < (α a).re := by
  classical
  let e := (InfiniteAdelicGroupPoints.completions F G).toHomeomorph
  let U := {a : G∞ | 0 < (α a).re}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hα)
  have hU₁ : (1 : G∞) ∈ U := by simp [U, hα₁]
  have hN : e '' U ∈ 𝓝 (fun v : NumberField.InfinitePlace F => (1 : Gi v)) := by
    apply (e.isOpenMap U hU).mem_nhds
    exact ⟨1, hU₁, (InfiniteAdelicGroupPoints.completions F G).map_one⟩
  rw [nhds_pi, Filter.mem_pi'] at hN
  obtain ⟨J, V, hV, hsub⟩ := hN
  have hreal (v : RP) := exists_chartBump (realInfiniteBasisCoordinates F A v)
    (realInfiniteBasisCoordinates_openEmbedding F A v) 1 (interior (V v.val)) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (hV v.val))
  have hcomplex (v : CP) := exists_chartBump (complexInfiniteBasisCoordinates F A v)
    (complexInfiniteBasisCoordinates_openEmbedding F A v) 1 (interior (V v.val)) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (hV v.val))
  choose ΦR hR₁ hRpos hR using hreal
  choose ΦC hC₁ hCpos hC using hcomplex
  refine ⟨ΦR, ΦC, ?_, ?_, ?_⟩
  · simp only [infiniteZetaTestProduct, map_one, hR₁, hC₁, Finset.prod_const_one, one_mul]
  · intro a
    choose r hr hr' using fun v : RP => hRpos v
      (realInfiniteBasisCoordinates F A v (InfiniteAdelicGroupPoints.atPlace F G v.val a))
    choose c hc hc' using fun v : CP => hCpos v
      (complexInfiniteBasisCoordinates F A v (InfiniteAdelicGroupPoints.atPlace F G v.val a))
    refine ⟨(∏ v, r v) * ∏ v, c v,
      mul_nonneg (Finset.prod_nonneg fun v _ => hr v) (Finset.prod_nonneg fun v _ => hc v), ?_⟩
    simp only [infiniteZetaTestProduct, hr', hc', Complex.ofReal_mul, Complex.ofReal_prod]
  · intro a ha
    have hmem : e a ∈ Set.pi (↑J : Set (NumberField.InfinitePlace F)) V := by
      intro v _
      change InfiniteAdelicGroupPoints.atPlace F G v a ∈ V v
      by_cases hv : v.IsReal
      · let vr : RP := ⟨v, hv⟩
        apply interior_subset
        apply hR vr
        intro hz
        apply ha
        have hzero : (∏ u : RP, ΦR u (realInfiniteBasisCoordinates F A u
            (InfiniteAdelicGroupPoints.atPlace F G u.val a))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ vr) hz
        rw [infiniteZetaTestProduct, hzero, zero_mul]
      · let vc : CP := ⟨v, InfinitePlace.not_isReal_iff_isComplex.mp hv⟩
        apply interior_subset
        apply hC vc
        intro hz
        apply ha
        have hzero : (∏ u : CP, ΦC u (complexInfiniteBasisCoordinates F A u
            (InfiniteAdelicGroupPoints.atPlace F G u.val a))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ vc) hz
        rw [infiniteZetaTestProduct, hzero, mul_zero]
    obtain ⟨a', ha', haa⟩ := hsub hmem
    exact e.injective haa ▸ ha'

variable [Algebra.IsCentral F A] [IsSimpleRing A]

omit [Algebra.IsCentral F A] in
/-- The archimedean test on a group point is the corresponding product of global row factors. -/
theorem infiniteZetaTestProduct_eq_row (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ)
    (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ) (a : AdelicGroupPoints F G) :
    let X := rowCoordinates F A (adelicUnitEquiv F A a).val
    infiniteZetaTestProduct F A ΦR ΦC (infinite F G a) =
      (∏ v, ΦR v (realRowCoordinates F d v X)) * ∏ v, ΦC v (complexRowCoordinates F d v X) := by
  have h (v : NumberField.InfinitePlace F) (j : Fin d) :=
    adeleProjection_rowCoordinates F A (.inl v) (adelicUnitEquiv F A a).val j
  simp_rw [evalAlgebra_adelicUnitEquiv] at h
  unfold infiniteZetaTestProduct
  simp_rw [← atInfinitePlace_eq_atPlace_infinite F G]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    congr 1
    funext j
    exact congrArg (ringEquivRealOfIsReal v.property) (h v.val j).symm
  · apply Finset.prod_congr rfl
    intro v _
    congr 1
    funext j
    exact congrArg (ringEquivComplexOfIsComplex v.property) (h v.val j).symm

end Langlands.Automorphic.DivisionZeta
