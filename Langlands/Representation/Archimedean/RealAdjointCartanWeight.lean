import Langlands.Algebra.AdjointTransverseBaseChange
import Langlands.Algebra.CartanCorootIsometry
import Langlands.Algebra.CartanTransverseRootLineProduct
import Langlands.Analysis.BilinFormPolynomialEvaluation
import Langlands.Representation.Archimedean.RealAdjointCentralizerQuadraticWeight

/-! # The transverse square-root weight on a real Cartan -/

open Filter Function LieAlgebra LieModule Module TensorProduct MvPolynomial
open scoped ContDiff TensorProduct Topology

noncomputable section

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.LinearAlgebra

private theorem eventuallyEq_const_mul_ofReal_sqrt_abs {V : Type*} [TopologicalSpace V]
    {x : V} {d : V → ℝ} {p : V → ℂ} {c : ℂ}
    (hd : ContinuousAt d x) (hp : ContinuousAt p x) (hx : d x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, (d y : ℂ) = c * p y ^ 2) :
    ∃ a : ℂ, a ≠ 0 ∧ (fun y ↦ (Real.sqrt |d y| : ℂ)) =ᶠ[𝓝 x] fun y ↦ a * p y := by
  have hpx : p x ≠ 0 := by
    intro h
    have hsx := hs.self_of_nhds
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hsx
    exact hx (Complex.ofReal_eq_zero.mp hsx)
  let r (y : V) : ℂ := (Real.sqrt |d y| : ℂ) / p y
  have hr : ContinuousAt r x :=
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp hd.abs)
      ).div hp hpx
  have hrx : r x ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hx))) hpx
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ∀ᶠ y in 𝓝 x, |d y| = ε * d y := by
    rcases lt_or_gt_of_ne hx with h | h
    · refine ⟨-1, ?_⟩
      filter_upwards [hd.eventually_lt continuousAt_const h] with y hy
      rw [abs_of_neg hy, neg_one_mul]
    · refine ⟨1, ?_⟩
      filter_upwards [continuousAt_const.eventually_lt hd h] with y hy
      rw [abs_of_pos hy, one_mul]
  have hsq : ∀ᶠ y in 𝓝 x, r y ^ 2 = (ε : ℂ) * c := by
    filter_upwards [hs, hε, hp.eventually_ne hpx] with y hsy hεy hpy
    have hδ : (Real.sqrt |d y| : ℂ) ^ 2 = ((|d y| : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (abs_nonneg (d y))
    dsimp only [r]
    rw [div_pow, hδ, hεy, Complex.ofReal_mul, hsy, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hpy)]
  refine ⟨r x, hrx, ?_⟩
  filter_upwards [hsq, hp.eventually_ne hpx, hr.eventually_ne (CharZero.eq_neg_self_iff.not.mpr hrx)]
    with y hsy hpy hny
  have he : r y = r x :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hsy.trans hsq.self_of_nhds.symm)).resolve_right hny
  exact (div_eq_iff hpy).mp he

variable {L V : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "LC" => ℂ ⊗[ℝ] L
local notation "oneTensor" s => TensorProduct.tmul ℝ (1 : ℂ) s

variable [IsKilling ℂ (ℂ ⊗[ℝ] L)] {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)}
  [H.IsCartanSubalgebra] [IsTriangularizable ℂ H (ℂ ⊗[ℝ] L)] {s : L}

local notation "P" => IsKilling.rootSystem H
local notation "rootForm" => rootLineForm (IsKilling.rootSystem H)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

/-- The product over the root lines vanishing on the centralizer parameter,
evaluated along a real form of the Cartan. -/
def realCartanVanishingRootLineProduct (u : H) (J : V →ₗ[ℝ] H) (x : V) : ℂ :=
  ∏ j : {j : RootLines P // rootForm j u = 0}, rootForm j.1 (J x)

private theorem realCartanRootLineProduct_factor (u : H) (J : V →ₗ[ℝ] H) (x : V) :
    realCartanVanishingRootLineProduct u J x * cartanTransverseRootLineProduct u (J x) =
      ∏ j : RootLines P, rootForm j (J x) := by
  classical
  let F : RootLines P → ℂ := fun j ↦ rootForm j (J x)
  let S := Finset.univ.filter fun j : RootLines P ↦ rootForm j u = 0
  change (∏ j : {j : RootLines P // rootForm j u = 0}, F j.1) *
    (∏ j : CartanTransverseRootLines u, F j.1) = _
  rw [← Finset.prod_subtype S (by simp [S]) F, ← Finset.prod_subtype Sᶜ (by simp [S]) F]
  exact Finset.prod_mul_prod_compl S F

/-- On the real Cartan, the weight times the product over the vanishing
root lines agrees locally with a constant multiple of the full product. -/
theorem eventuallyEq_adjointTransverseWeight_mul_rootLineProduct [FiniteDimensional ℝ V]
    (hu : (oneTensor s) ∈ H) (j : V →L[ℝ] Z) (J : V →ₗ[ℝ] H)
    (hJ : ∀ y, (J y : LC) = oneTensor ((j y : Z) : L))
    {x : V} (hx : adjointTransverseDeterminant s (j x) ≠ 0) :
    let u : H := ⟨oneTensor s, hu⟩
    ∃ a : ℂ, a ≠ 0 ∧ (fun y ↦ adjointTransverseWeight s (j y) •
        realCartanVanishingRootLineProduct u J y) =ᶠ[𝓝 x]
      fun y ↦ a * ∏ i : RootLines P, rootForm i (J y) := by
  intro u
  let d := adjointTransverseDeterminant s ∘ j
  let p := cartanTransverseRootLineProduct u ∘ J
  have hd : ContinuousAt d x :=
    (contDiff_adjointTransverseDeterminant s).continuous.continuousAt.comp j.continuous.continuousAt
  have hp : ContinuousAt p x := by
    apply Continuous.continuousAt
    change Continuous (fun y ↦ ∏ i : CartanTransverseRootLines u, rootForm i.1 (J y))
    refine continuous_finsetProd _ (fun i _ ↦ ?_)
    let c : V →ₗ[ℝ] ℂ := ((rootForm i.1).restrictScalars ℝ).comp J
    exact c.continuous_of_finiteDimensional
  have hs (y : V) : (d y : ℂ) =
      (-1 : ℂ) ^ Fintype.card (CartanTransverseRootLines u) * p y ^ 2 := by
    have hy : adjointCentralizerBaseChangePoint (A := ℂ) (j y) =
        ⟨(J y : LC), cartan_mem_adjointCentralizer u (J y)⟩ :=
      Subtype.ext (hJ y).symm
    change algebraMap ℝ ℂ (LinearMap.det (adjointCentralizerTransverseAction s (j y))) = _
    rw [← det_adjointCentralizerTransverseAction_baseChange (A := ℂ), hy]
    exact det_adjointCentralizerTransverseAction_cartan_eq_sq u (J y)
  obtain ⟨a, ha, he⟩ := eventuallyEq_const_mul_ofReal_sqrt_abs hd hp hx (Eventually.of_forall hs)
  refine ⟨a, ha, ?_⟩
  filter_upwards [he] with y hy
  change (Real.sqrt |d y| : ℂ) * realCartanVanishingRootLineProduct u J y = _
  rw [hy, mul_assoc, mul_comm (p y)]
  change a * (realCartanVanishingRootLineProduct u J y * cartanTransverseRootLineProduct u (J y)) = _
  rw [realCartanRootLineProduct_factor]

section Laplacian

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Basis κ ℝ V) (c : Basis κ ℂ H) (J : V →ₗ[ℝ] H)
  (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
  (BC : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)) (hC : (BC.restrict H.toSubmodule).Nondegenerate)
  (hSymm : BC.IsSymm) (hInv : BC.lieInvariant (ℂ ⊗[ℝ] L))
  (hJb : ∀ i, J (b i) = c i)
  (hBC : ∀ v w, BC (J v : ℂ ⊗[ℝ] L) (J w : ℂ ⊗[ℝ] L) = (B v w : ℂ))

omit [FiniteDimensional ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
  [H.IsCartanSubalgebra] [IsTriangularizable ℂ H (ℂ ⊗[ℝ] L)] in
include hJb hBC in
private theorem bilinFormLaplacian_realCartan_product_eq_zero_of_harmonic
    {τ : Type*} [Fintype τ] (l : τ → H →ₗ[ℂ] ℂ) (a : ℂ)
    (h : bilinFormPolynomialLaplacian c (BC.restrict H) hC c
      (hyperplaneProductPolynomial c l) = 0) (x : V) :
    bilinFormLaplacian B hB b (fun y ↦ a * ∏ i, l i (J y)) x = 0 := by
  let e := c.equivFun
  let : NormedAddCommGroup H := NormedAddCommGroup.induced H (κ → ℂ) e e.injective
  let : NormedSpace ℂ H := NormedSpace.induced ℂ H (κ → ℂ) e
  let : NormedSpace ℝ H := NormedSpace.induced ℝ H (κ → ℂ) (e.restrictScalars ℝ)
  let : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  let Jc : V →L[ℝ] H := J.toContinuousLinearMap
  let p := hyperplaneProductPolynomial c l
  have hp (y : V) : eval (c.repr (Jc y)) (a • p) = a * ∏ i, l i (J y) := by
    simp only [p, hyperplaneProductPolynomial, smul_eq_C_mul, map_mul, eval_C,
      map_prod, eval_linearFormPolynomial]
    rfl
  have hh : bilinFormPolynomialLaplacian c (BC.restrict H) hC c (a • p) = 0 := by
    simp only [bilinFormPolynomialLaplacian, Derivation.map_smul, ← Finset.smul_sum]
    change a • bilinFormPolynomialLaplacian c (BC.restrict H) hC c p = 0
    rw [h, smul_zero]
  simp_rw [← hp]
  rw [bilinFormLaplacian_evalPolynomial_comp c b c Jc B hB (BC.restrict H) hC hJb hBC, hh, map_zero]

include hJb hBC hC hSymm hInv in
/-- The product of the root lines vanishing on the slice parameter is
harmonic for a compatible real Cartan form. -/
theorem bilinFormLaplacian_realCartanVanishingRootLineProduct (u : H) (x : V) :
    bilinFormLaplacian B hB b (realCartanVanishingRootLineProduct u J) x = 0 := by
  have hPres (i : H.root) (v w : H) :
      (BC.restrict H) ((P).coreflection i v) ((P).coreflection i w) = (BC.restrict H) v w :=
    (cartanCorootBilinIsometry BC hInv hSymm i).map_app w v
  have h := bilinFormPolynomialLaplacian_vanishingRootLineProduct_eq_zero P u c
    (BC.restrict H) hC c hPres
  change bilinFormLaplacian B hB b
    (fun y ↦ ∏ i : {i : RootLines P // rootForm i u = 0}, rootForm i.1 (J y)) x = 0
  simpa only [one_mul] using
    bilinFormLaplacian_realCartan_product_eq_zero_of_harmonic b c J B hB BC hC hJb hBC
      (fun i : {i : RootLines P // rootForm i u = 0} ↦ rootForm i.1) 1 h x

include hJb hBC hC hSymm hInv in
/-- After multiplication by the transverse weight, the product over the
vanishing root lines is harmonic on the transverse invertible locus of the real Cartan. -/
theorem bilinFormLaplacian_realCartanWeightedVanishingRootLineProduct
    (hu : (oneTensor s) ∈ H) (j : V →L[ℝ] Z)
    (hJ : ∀ y, (J y : LC) = oneTensor ((j y : Z) : L))
    {x : V} (hx : adjointTransverseDeterminant s (j x) ≠ 0) :
    let u : H := ⟨oneTensor s, hu⟩
    bilinFormLaplacian B hB b (fun y ↦ adjointTransverseWeight s (j y) •
      realCartanVanishingRootLineProduct u J y) x = 0 := by
  let : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  intro u
  obtain ⟨a, _, he⟩ := eventuallyEq_adjointTransverseWeight_mul_rootLineProduct hu j J hJ hx
  have hPres (i : H.root) (v w : H) :
      (BC.restrict H) ((P).coreflection i v) ((P).coreflection i w) = (BC.restrict H) v w :=
    (cartanCorootBilinIsometry BC hInv hSymm i).map_app w v
  have h := bilinFormPolynomialLaplacian_rootLineProduct_eq_zero P c (BC.restrict H) hC c hPres
  have hLap := bilinFormLaplacian_realCartan_product_eq_zero_of_harmonic b c J B hB BC hC hJb hBC
    rootForm a h x
  change (fun y ↦ adjointTransverseWeight s (j y) • realCartanVanishingRootLineProduct u J y)
    =ᶠ[𝓝 x] fun y ↦ a * ∏ i : RootLines P, rootForm i (J y) at he
  unfold bilinFormLaplacian at *
  rw [(he.iteratedFDeriv ℝ 2).self_of_nhds]
  exact hLap

end Laplacian

end Langlands.Archimedean
