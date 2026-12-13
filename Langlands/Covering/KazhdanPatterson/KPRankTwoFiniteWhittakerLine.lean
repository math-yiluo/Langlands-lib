import Langlands.Analysis.Meromorphic.HalfPlaneContinuation
import Langlands.Analysis.Meromorphic.KernelInvariantLineValues
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerAnalyticHelpers
import Langlands.Covering.KazhdanPatterson.KPWhittakerDeterminantTwist

/-! # The root line in the rank-two finite Whittaker continuation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open scoped _root_.Topology Manifold

local notation "Parameters" => (Fin 2 → ℂ)

/-- The parameter of the positive root of `GL₂`. -/
def kpRankTwoRootDifference : Parameters →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 -
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1

@[simp] theorem kpRankTwoRootDifference_apply (ν : Parameters) :
    kpRankTwoRootDifference ν = ν 0 - ν 1 := rfl

/-- The trace-zero direction in which the positive root has value one. -/
def kpRankTwoRootDirection : Parameters := ![1 / 2, -(1 / 2)]

@[simp] theorem kpRankTwoRootDifference_direction :
    kpRankTwoRootDifference kpRankTwoRootDirection = 1 := by
  norm_num [kpRankTwoRootDirection]

@[simp] theorem kpRankTwoRootDifference_smul_direction (z : ℂ) :
    kpRankTwoRootDifference (z • kpRankTwoRootDirection) = z := by
  rw [map_smul, kpRankTwoRootDifference_direction, smul_eq_mul, mul_one]

private theorem kpRankTwo_eq_const_of_rootDifference_eq_zero {u : Parameters}
    (hu : kpRankTwoRootDifference u = 0) (i : Fin 2) : u i = u 0 := by
  rw [kpRankTwoRootDifference_apply] at hu
  fin_cases i
  · rfl
  · exact (sub_eq_zero.mp hu).symm

private theorem exists_kpRankTwo_rootLine_add_const (ν : Parameters) :
    ∃ a : ℂ, ν = fun i => (kpRankTwoRootDifference ν • kpRankTwoRootDirection) i + a := by
  let u := ν - kpRankTwoRootDifference ν • kpRankTwoRootDirection
  have hu : kpRankTwoRootDifference u = 0 := by
    rw [show u = ν - kpRankTwoRootDifference ν • kpRankTwoRootDirection from rfl, map_sub,
      kpRankTwoRootDifference_smul_direction, sub_self]
  refine ⟨u 0, funext fun i => ?_⟩
  rw [← kpRankTwo_eq_const_of_rootDifference_eq_zero hu i]
  change ν i = (kpRankTwoRootDifference ν • kpRankTwoRootDirection) i +
    (ν i - (kpRankTwoRootDifference ν • kpRankTwoRootDirection) i)
  ring

theorem kpRankTwoPositiveRoots_eq :
    Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2) = {(0, 1)} := by
  decide

/-- The dominant condition for the Eisenstein series on the rank-two parameter space. -/
theorem mem_kpEisensteinConvergenceSet_of_kpRankTwoRootDifference {l : Fin 2 → ℝ} {ν : Parameters}
    (hν : 1 - l 0 + l 1 < (kpRankTwoRootDifference ν).re) :
    ν ∈ kpEisensteinConvergenceSet l := by
  simp only [kpRankTwoRootDifference_apply, Complex.sub_re] at hν
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  change 1 < (l 0 + (ν 0).re) - (l 1 + (ν 1).re)
  linarith

section GlobalCoefficient

variable {K : Type*} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {E : Type*} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K 2} {σ : RationalGL K 2 →* E}

/-- At the identity the coefficient of a flat Eisenstein family depends only on the root
parameter. This uses the determinant twist on the common shift away from the trace-zero line. -/
theorem borelWhittakerCoefficient_genuineEisensteinSeries_flat_rootLine
    (U : UnipotentLiftFamily p σ) (ψ : AddChar (Adeles K) Circle) (f : E → ℂ)
    (ν : Parameters) :
    borelWhittakerCoefficient U ψ
        (genuineEisensteinSeries σ (BlockShape.singletons 2) (flatBorelFamily p f ν)) 1 =
      borelWhittakerCoefficient U ψ
        (genuineEisensteinSeries σ (BlockShape.singletons 2)
          (flatBorelFamily p f (kpRankTwoRootDifference ν • kpRankTwoRootDirection))) 1 := by
  obtain ⟨a, ha⟩ := exists_kpRankTwo_rootLine_add_const ν
  have h := borelWhittakerCoefficient_genuineEisensteinSeries_flat_add_const U ψ f
    (kpRankTwoRootDifference ν • kpRankTwoRootDirection) a 1
  rw [← ha] at h
  simpa [borelDeterminantTwist] using h

end GlobalCoefficient

section ComplexProducts

variable {ι : Type*} [Fintype ι]

/-- The product of coordinate Jacquet integrals along the trace-zero line. -/
def kpRankTwoJacquetLineProduct (s : ι → Parameters) (J : ι → Parameters → ℂ) (z : ℂ) : ℂ :=
  ∏ w, J w (s w + z • kpRankTwoRootDirection)

/-- The product of normalized complex Whittaker factors along the trace-zero line. -/
def kpRankTwoArchimedeanWhittakerLineProduct (n : ℕ) (k : ι → Fin 2 → ℤ)
    (s : ι → Parameters) (J : ι → Parameters → ℂ) (z : ℂ) : ℂ :=
  ∏ w, kpComplexNormalizedWhittakerFactor n (k w) (s w + z • kpRankTwoRootDirection) *
    J w (s w + z • kpRankTwoRootDirection)

theorem differentiable_kpRankTwoJacquetLineProduct {s : ι → Parameters}
    {J : ι → Parameters → ℂ} (hJ : ∀ w, Differentiable ℂ (J w)) :
    Differentiable ℂ (kpRankTwoJacquetLineProduct s J) := by
  apply differentiable_finset_prod_fun
  intro w hw
  exact (hJ w).comp ((differentiable_const (s w)).add
    (differentiable_id.smul_const kpRankTwoRootDirection))

/-- The nonzero locus of an entire Jacquet product that is nonzero at the origin meets every
right half-plane. -/
theorem exists_kpRankTwoJacquetLineProduct_ne_zero {s : ι → Parameters}
    {J : ι → Parameters → ℂ} (hJ : ∀ w, Differentiable ℂ (J w))
    (hJ₀ : ∀ w, J w (s w) ≠ 0) (b : ℝ) :
    ∃ z, b < z.re ∧ kpRankTwoJacquetLineProduct s J z ≠ 0 := by
  by_contra! h
  let z₀ : ℂ := ((b + 1 : ℝ) : ℂ)
  have hz₀ : b < z₀.re := by simp [z₀]
  have hzero : kpRankTwoJacquetLineProduct s J =ᶠ[𝓝 z₀] fun _ => 0 :=
    mem_of_superset ((isOpen_halfPlane b).mem_nhds hz₀) fun z hz => h z hz
  have ha := (differentiable_kpRankTwoJacquetLineProduct (s := s) hJ).differentiableOn.analyticOnNhd
    isOpen_univ
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z₀) hzero (mem_univ (0 : ℂ))
  have hP₀ : kpRankTwoJacquetLineProduct s J 0 ≠ 0 := by
    simp only [kpRankTwoJacquetLineProduct, zero_smul, add_zero]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hJ₀ w
  exact hP₀ hz

theorem kpRankTwoArchimedeanWhittakerLineProduct_ne_zero {n : ℕ} (hn : 0 < n)
    (k : ι → Fin 2 → ℤ) {s : ι → Parameters} {J : ι → Parameters → ℂ} {z : ℂ}
    (hs : ∀ w, -(s w 0 - s w 1).re < z.re)
    (hJ : kpRankTwoJacquetLineProduct s J z ≠ 0) :
    kpRankTwoArchimedeanWhittakerLineProduct n k s J z ≠ 0 := by
  unfold kpRankTwoJacquetLineProduct at hJ
  refine Finset.prod_ne_zero_iff.mpr fun w hw => mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mp hJ w hw)
  let t := s w + z • kpRankTwoRootDirection
  have ht : ∀ i j : Fin 2, i < j → -((n : ℝ)⁻¹) < (t i - t j).re := by
    intro i j hij
    have hpos : 0 < (t 0 - t 1).re := by
      have h := congrArg Complex.re (map_add kpRankTwoRootDifference (s w)
        (z • kpRankTwoRootDirection))
      simp only [kpRankTwoRootDifference_smul_direction, Complex.add_re] at h
      change (kpRankTwoRootDifference t).re = (kpRankTwoRootDifference (s w)).re + z.re at h
      rw [kpRankTwoRootDifference_apply, kpRankTwoRootDifference_apply] at h
      linarith [hs w]
    fin_cases i <;> fin_cases j <;> norm_num at hij
    exact (neg_nonpos.mpr (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_lt hpos
  exact mul_ne_zero (inv_ne_zero (kpComplexMetaplecticGammaFactor_ne_zero (k w) ht))
    (kpComplexMetaplecticLProduct_ne_zero hn (k w) ht)

/-- The determinant twist in the complex Jacquet evaluations, together with the root-difference
dependence of the normalizing factors, reduces the archimedean product to the root line. -/
theorem kpRankTwoArchimedeanWhittakerLineProduct_eq (n : ℕ) (k : ι → Fin 2 → ℤ)
    (s : ι → Parameters) {J : ι → Parameters → ℂ}
    (hJ : ∀ w t a, J w (fun i => t i + a) = J w t) (ν : Parameters) :
    (∏ w, kpComplexNormalizedWhittakerFactor n (k w) (s w + ν) * J w (s w + ν)) =
      kpRankTwoArchimedeanWhittakerLineProduct n k s J (kpRankTwoRootDifference ν) := by
  obtain ⟨a, ha⟩ := exists_kpRankTwo_rootLine_add_const ν
  refine Finset.prod_congr rfl fun w hw => ?_
  have ht : s w + ν = fun i => (s w + kpRankTwoRootDifference ν • kpRankTwoRootDirection) i + a := by
    ext i
    change s w i + ν i = s w i + (kpRankTwoRootDifference ν • kpRankTwoRootDirection) i + a
    rw [add_assoc, ← show ν i = (kpRankTwoRootDifference ν • kpRankTwoRootDirection) i + a
      from congrFun ha i]
  rw [ht, kpComplexNormalizedWhittakerFactor_add_const, hJ]

end ComplexProducts

set_option maxHeartbeats 800000 in
/-- The factorization and normalized limit in Corollary II.2.4 descend to the rank-two
root line. The factorization holds on the image of the dense open domain `V'` in the right
half-plane. The limit holds along the punctured line even when the line meets its complement. -/
theorem exists_kpRankTwoFiniteWhittakerLine
    {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n) (k : ι → Fin 2 → ℤ)
    (s : ι → Parameters) {J : ι → Parameters → ℂ}
    (hJ : ∀ w, Differentiable ℂ (J w)) (hJ₀ : ∀ w, J w (s w) ≠ 0)
    (hJshift : ∀ w t a, J w (fun i => t i + a) = J w t)
    {b₀ : ℝ} (hb₀ : ∀ w, -(s w 0 - s w 1).re ≤ b₀)
    {Φ W : Parameters → ℂ} {V V' : Set Parameters}
    (hΦ : IsMeromorphicOn 𝓘(ℂ, Parameters) Φ V)
    (hV' : IsOpen V') (hV'd : Dense V') (hV'V : V' ⊆ V)
    (hW : ∀ ν, b₀ < (kpRankTwoRootDifference ν).re →
      W ν = W (kpRankTwoRootDifference ν • kpRankTwoRootDirection))
    {R B : ℂ → ℂ} {C : ℂ}
    (hEq : ∀ ν ∈ V',
      Φ ν * (∏ w, kpComplexNormalizedWhittakerFactor n (k w) (s w + ν) * J w (s w + ν)) =
        R (kpRankTwoRootDifference ν) * W ν)
    (hB : MeromorphicAt B 0)
    (hlim : Tendsto (fun ν => B (kpRankTwoRootDifference ν) * Φ ν) (𝓝[V] 0) (𝓝 C)) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ ν ∈ V', b₀ < (kpRankTwoRootDifference ν).re →
        F (kpRankTwoRootDifference ν) *
            kpRankTwoArchimedeanWhittakerLineProduct n k s J (kpRankTwoRootDifference ν) =
          R (kpRankTwoRootDifference ν) * W (kpRankTwoRootDifference ν • kpRankTwoRootDirection)) ∧
      Tendsto (fun z => B z * F z) (𝓝[≠] 0) (𝓝 C) := by
  let ℓ := kpRankTwoRootDifference
  let v := kpRankTwoRootDirection
  let P := kpRankTwoJacquetLineProduct s J
  let A := kpRankTwoArchimedeanWhittakerLineProduct n k s J
  let O := ℓ ⁻¹' {z : ℂ | b₀ < z.re ∧ P z ≠ 0}
  have hO : IsOpen O :=
    ((isOpen_halfPlane b₀).inter (isOpen_ne_fun
      (differentiable_kpRankTwoJacquetLineProduct hJ).continuous continuous_const)).preimage
      ℓ.toContinuousLinearMap.continuous
  have hOne : O.Nonempty := by
    obtain ⟨z, hz, hzP⟩ := exists_kpRankTwoJacquetLineProduct_ne_zero hJ hJ₀ b₀
    refine ⟨z • v, ?_⟩
    change b₀ < (ℓ (z • v)).re ∧ P (ℓ (z • v)) ≠ 0
    rw [show ℓ (z • v) = z from kpRankTwoRootDifference_smul_direction z]
    exact ⟨hz, hzP⟩
  have hline (ν : Parameters) (hν : ν ∈ V') (hbν : b₀ < (ℓ ν).re) :
      Φ ν * A (ℓ ν) = R (ℓ ν) * W (ℓ ν • v) := by
    change Φ ν * kpRankTwoArchimedeanWhittakerLineProduct n k s J (kpRankTwoRootDifference ν) =
      R (kpRankTwoRootDifference ν) * W (kpRankTwoRootDifference ν • kpRankTwoRootDirection)
    rw [← kpRankTwoArchimedeanWhittakerLineProduct_eq n k s hJshift, ← hW ν hbν]
    exact hEq ν hν
  have hpatch (u : Parameters) (hu : ℓ u = 0) :
      ∃ U : Set Parameters, IsOpen U ∧ U.Nonempty ∧
        ∀ x ∈ U, x ∈ V' → x + u ∈ V' → Φ (x + u) = Φ x := by
    refine ⟨O, hO, hOne, fun x hx hxV hxuV => ?_⟩
    have hℓ : ℓ (x + u) = ℓ x := by rw [map_add, hu, add_zero]
    have hb : b₀ < (ℓ x).re := hx.1
    have hA : A (ℓ x) ≠ 0 := kpRankTwoArchimedeanWhittakerLineProduct_ne_zero hn k
      (fun w => (hb₀ w).trans_lt hb) hx.2
    have h := hline (x + u) hxuV (hℓ.symm ▸ hb)
    rw [hℓ, ← hline x hxV hb] at h
    exact mul_right_cancel₀ hA h
  have hΦ' := hΦ.restrict_domain hV' hV'd hV'V
  let F := normalFormLineRestriction Φ V' v
  refine ⟨F, fun z => (normalFormLineRestriction_meromorphicNFOn (mem_univ z)).meromorphicAt,
    fun ν hν hb => ?_, ?_⟩
  · have h := (normalFormLineRestriction_eq_of_mem hΦ' ℓ kpRankTwoRootDifference_direction
      hpatch hν).2
    change F (ℓ ν) = Φ ν at h
    rw [h]
    exact hline ν hν hb
  · apply tendsto_mul_normalFormLineRestriction_of_tendsto hΦ' ℓ
      kpRankTwoRootDifference_direction hpatch hB
    simpa only [zero_smul] using hlim.mono_left (nhdsWithin_mono _ hV'V)

end Langlands.KazhdanPatterson
