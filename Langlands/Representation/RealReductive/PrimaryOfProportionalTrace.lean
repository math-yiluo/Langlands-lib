import Langlands.Representation.RealReductive.CompactAverageWordCompression
import Langlands.Representation.RealReductive.FullSliceAverageTraceBound
import Langlands.Representation.RealReductive.FullSliceLocalTraceDensity
import Langlands.Representation.RealReductive.HarishChandraClosure

/-! # Primary composition factors from proportional integrated traces -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "Kc" => R.maximalCompact
local notation "Words" => FreeAlgebra ℂ (Kc ⊕ R.complexLieAlgebra)

namespace CompactCompression

section Profile

variable (R) (π : HilbertRepresentation.{v,w} G)
  (P : π.Space →L[ℂ] π.Space) [FiniteDimensional ℂ P.range]
  (i : P.range →ₗ[ℂ] (hilbertGKModule R π).Space)

local notation "X" => hilbertGKModule R π
local notation "ι₀" => hcIncl R π
local notation "e" => stdOrthonormalBasis ℂ P.range

/-- The diagonal sum with a Harish-Chandra endomorphism inserted before the group action. -/
def orbitTrace : Module.End ℂ (X).Space →ₗ[ℂ] (G → ℂ) where
  toFun T g := ∑ j, ⟪e j, P.rangeRestrict (π.action g (ι₀ (T (i (e j)))))⟫_ℂ
  map_add' T U := by
    funext g
    simp only [LinearMap.add_apply, map_add, inner_add_right, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' z T := by
    funext g
    simp only [LinearMap.smul_apply, map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]

local notation "Φ" => orbitTrace R π P i

omit [IsTopologicalGroup G] in
private theorem orbitTrace_one_aux (L : P.range →L[ℂ] P.range) :
    ∑ j, ⟪e j, L (e j)⟫_ℂ = LinearMap.trace ℂ P.range L.toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (e).toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rfl

private theorem orbitTrace_one (T : Module.End ℂ (X).Space) :
    Φ T 1 = Langlands.CharacterSeparation.compressedTrace i
      (P.rangeRestrict.toLinearMap.comp ι₀) T := by
  let L := P.rangeRestrict.toLinearMap.comp ((ι₀).comp (T.comp i))
  simp only [orbitTrace, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_apply_eq_self]
  exact orbitTrace_one_aux π P L.toContinuousLinearMap

private theorem orbitTrace_id (hi : ∀ y, ι₀ (i y) = y.val) : Φ 1 = traceFunction π P := by
  funext g
  let : CompleteSpace P.range := FiniteDimensional.complete ℂ P.range
  change _ = operatorTrace (P.range.subtypeL.comp (P.rangeRestrict.comp (π.action g)))
  rw [(operatorTrace_finite_compression P.range.subtypeL (P.rangeRestrict.comp (π.action g))).2,
    operatorTrace_eq_sum_diagonal e]
  simp only [orbitTrace, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, hi,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

private theorem orbitTrace_compact (T : Module.End ℂ (X).Space) (k : Kc) (g : G) :
    Φ ((X).compactAction k * T) g = Φ T (g * (k : G)) := by
  simp only [orbitTrace, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp]
  rfl

private theorem hasDerivAt_orbitTrace (T : Module.End ℂ (X).Space) (Y : R.lieAlgebra) (g : G) :
    HasDerivAt (fun t : ℝ => Φ T (g * R.exp (t • Y)))
      (Φ ((X).lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) * T) g) 0 := by
  simp only [orbitTrace, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
  let F := (innerSL ℂ (e j)).comp (P.rangeRestrict.comp (π.action g))
  have h := hasDerivAt_matrixCoeff_exp (isHarishChandraModuleOf_harishChandra R π.toFrechet)
    F Y (T (i (e j))) 0
  simp only [zero_smul, R.exp_zero, map_one, one_apply_eq_self] at h
  exact h

end Profile

section Transfer

variable {π : HilbertRepresentation.{v,w} G} {σ : HilbertRepresentation.{v,w'} G}
  (P : π.Space →L[ℂ] π.Space) (Q : σ.Space →L[ℂ] σ.Space)
  [FiniteDimensional ℂ P.range] [FiniteDimensional ℂ Q.range]
  (i : P.range →ₗ[ℂ] (hilbertGKModule R π).Space)
  (j : Q.range →ₗ[ℂ] (hilbertGKModule R σ).Space)

local notation "X" => hilbertGKModule R π
local notation "Y" => hilbertGKModule R σ
local notation "Φ" => orbitTrace R π P i
local notation "Ψ" => orbitTrace R σ Q j

private theorem orbitTrace_word (c : ℂ) (a : Words) (T : Module.End ℂ (X).Space)
    (U : Module.End ℂ (Y).Space) (h : Ψ U = c • Φ T) :
    Ψ ((Y).wordAction a * U) = c • Φ ((X).wordAction a * T) := by
  induction a using FreeAlgebra.induction generalizing T U with
  | grade0 z =>
    simp only [map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, h, smul_comm z c]
  | grade1 x =>
    cases x with
    | inl k =>
      rw [GKModule.wordAction_compact, GKModule.wordAction_compact]
      funext g
      rw [Pi.smul_apply, orbitTrace_compact, orbitTrace_compact, h, Pi.smul_apply]
    | inr Z =>
      rw [GKModule.wordAction_lie, GKModule.wordAction_lie]
      induction Z using TensorProduct.inductionOn with
      | tmul z Z =>
        have hz : z ⊗ₜ[ℝ] Z = z • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp only [hz, map_smul, smul_mul_assoc, smul_comm c z]
        congr 1
        funext g
        have hs := hasDerivAt_orbitTrace R σ Q j U Z g
        rw [h] at hs
        exact hs.unique ((hasDerivAt_orbitTrace R π P i T Z g).const_smul c)
      | add Z W hz hw =>
        simp only [map_add, add_mul, hz, hw, smul_add]
  | mul a b ha hb =>
    rw [map_mul (Y).wordAction, map_mul (X).wordAction, mul_assoc, mul_assoc]
    exact ha _ _ (hb T U h)
  | add a b ha hb =>
    simp only [map_add, add_mul, ha T U h, hb T U h, smul_add]

/-- Proportional finite-rank trace functions give proportional compressed traces
for every word polynomial in the two Harish-Chandra actions. -/
theorem compressedTrace_of_traceFunction
    (hi : ∀ y, hcIncl R π (i y) = y.val) (hj : ∀ y, hcIncl R σ (j y) = y.val)
    (c : ℂ) (h : traceFunction σ Q = c • traceFunction π P) (a : Words) :
    Langlands.CharacterSeparation.compressedTrace j
      (Q.rangeRestrict.toLinearMap.comp (hcIncl R σ)) ((Y).wordAction a) =
    c * Langlands.CharacterSeparation.compressedTrace i
      (P.rangeRestrict.toLinearMap.comp (hcIncl R π)) ((X).wordAction a) := by
  rw [← orbitTrace_id R π P i hi, ← orbitTrace_id R σ Q j hj] at h
  have hw := orbitTrace_word P Q i j c a 1 1 h
  rw [mul_one, mul_one] at hw
  rw [← orbitTrace_one, ← orbitTrace_one, hw, Pi.smul_apply, smul_eq_mul]

end Transfer

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {π : HilbertRepresentation.{v,w} G} {σ : HilbertRepresentation.{v,w'} G}
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- Testing against left averages identifies the two continuous trace functions
up to the scalar in the integrated trace identity. -/
theorem traceFunction_of_proportionalTrace (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) (ν : Measure Kc) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (hπ : IsAdmissibleLC π.action Kc) (hσ : IsAdmissibleLC σ.action Kc)
    {a : C(Kc, ℂ)} (ha : IsLeftFinite a) (c : ℂ)
    (htrace : ∀ f : TestFunction R 1, operatorTrace (integratedOperator σ μ f) =
      c * operatorTrace (integratedOperator π μ f)) :
    traceFunction σ (average Kc ν σ a) = c • traceFunction π (average Kc ν π a) := by
  let P := average Kc ν π a
  let Q := average Kc ν σ a
  let : FiniteDimensional ℂ P.range := finite_average Kc ν π hπ ha
  let : FiniteDimensional ℂ Q.range := finite_average Kc ν σ hσ ha
  have hQ := continuous_traceFunction σ Q
  have hP : Continuous (c • traceFunction π P) := continuous_const.mul (continuous_traceFunction π P)
  funext g
  refine (R.eqOn_of_fullSlice_test_integrals (μ := μ) (χ := 1) h₀ hs isOpen_univ
    hQ.continuousOn hP.continuousOn ?_) (Set.mem_univ g)
  intro f _
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  have hfcont := ((R.mem_testFunction_of_fullSlice h₀ hs).mp f.property).1.continuous
  have hfcomp := ((mem_testFunction R).mp f.property).2.1
  refine ⟨((hfcont.comp continuous_subtype_val).mul
    (hQ.comp continuous_subtype_val)).integrable_of_hasCompactSupport hfcomp.mul_right,
    ((hfcont.comp continuous_subtype_val).mul
    (hP.comp continuous_subtype_val)).integrable_of_hasCompactSupport hfcomp.mul_right, ?_⟩
  have h := htrace (R.fullSliceLeftAverage ν h₀ hs f a)
  rw [R.integratedOperator_fullSliceLeftAverage, R.integratedOperator_fullSliceLeftAverage] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (f.val _) c]
  rw [integral_const_mul, integral_traceFunction, integral_traceFunction]
  exact h

end CompactCompression

open CompactCompression

/-- Proportional integrated traces on the full slice force every simple
Harish-Chandra subquotient of the second representation to be equivalent to
the irreducible Harish-Chandra module of the first. -/
theorem hasPrimaryCompositionFactors_of_proportionalTrace (R : RealReductiveGroup A G)
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {π : HilbertRepresentation.{v,w} G} {σ : HilbertRepresentation.{v,w'} G}
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hπ : IsAdmissibleLC π.action R.maximalCompact) (hσ : IsAdmissibleLC σ.action R.maximalCompact)
    (hirr : (hilbertGKModule R π).IsIrreducible) (c : ℂ)
    (htrace : ∀ f : TestFunction R 1, operatorTrace (integratedOperator σ μ f) =
      c * operatorTrace (integratedOperator π μ f)) :
    (hilbertGKModule R σ).HasPrimaryCompositionFactors (hilbertGKModule R π) := by
  let ν : Measure R.maximalCompact := Measure.haarMeasure ⊤
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts R.maximalCompact))⟩
  apply GKModule.hasPrimaryCompositionFactors_of_compressedTrace hirr
  intro x
  obtain ⟨a,ha,hx⟩ := exists_average_eq_self ν σ x
  let P := average R.maximalCompact ν π a
  let Q := average R.maximalCompact ν σ a
  let : FiniteDimensional ℂ P.range := finite_average R.maximalCompact ν π hπ ha
  let : FiniteDimensional ℂ Q.range := finite_average R.maximalCompact ν σ hσ ha
  let C := wordCompression ν π hπ ha
  let D := wordCompression ν σ hσ ha
  refine ⟨D,C,c,Subtype.ext hx, ?_⟩
  exact compressedTrace_of_traceFunction (R := R) (π := π) (σ := σ) P Q C.i D.i
    (fun _ => rfl) (fun _ => rfl) c (traceFunction_of_proportionalTrace μ h₀ hs ν hπ hσ ha c htrace)

end Langlands.RealReductive
