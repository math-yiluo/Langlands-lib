import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatTopology
import Langlands.Representation.RealReductive.SmoothInductionHilbertEquiv
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Affine dependence of infinitesimal translation in the flat picture -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.RealReductive.ParabolicPair Filter Module
open scoped _root_.Topology

universe u v b i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R}

private theorem differentiableAt_of_cexp_zero {f : ℝ → ℂ} (hc : ContinuousAt f 0)
    (h₀ : f 0 = 0) (hd : DifferentiableAt ℝ (fun t => Complex.exp (f t)) 0) :
    DifferentiableAt ℝ f 0 := by
  have hs : Complex.exp (f 0) ∈ Complex.slitPlane := by simp [h₀]
  refine (hd.hasDerivAt.clog_real hs).differentiableAt.congr_of_eventuallyEq ?_
  have h := Complex.continuous_im.continuousAt.comp hc
  have hm : (Complex.im ∘ f) 0 ∈ Set.Ioo (-Real.pi) Real.pi := by
    simpa only [Function.comp_apply, h₀, Complex.zero_im, Set.mem_Ioo, neg_lt_zero] using
      And.intro Real.pi_pos Real.pi_pos
  filter_upwards [h (isOpen_Ioo.mem_nhds hm)] with t ht
  exact (Complex.log_exp ht.1 ht.2.le).symm

private theorem height_line_diff (η : P.ComplexDual) (X : R.lieAlgebra) (k : R.maximalCompact) :
    DifferentiableAt ℝ (fun t : ℝ => η (P.iwasawaHeight ((R.exp (t • X))⁻¹ * k))) 0 := by
  apply differentiableAt_of_cexp_zero
  · let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have hη : Continuous fun H => η H :=
      (show P.splitPart →ₗ[ℝ] ℂ from η).continuous_of_finiteDimensional
    exact (hη.comp (P.continuous_iwasawaHeight.comp
      ((R.continuous_exp.comp (continuous_id.smul (continuous_const (y := X)))).inv.mul
        (continuous_const (y := (k : G)))))).continuousAt
  · simp [R.exp_zero, P.iwasawaHeight_compact]
  obtain ⟨D, h₀, _, hd⟩ := smooth_height_exp η
  have he (t : ℝ) :
      (k : G) * R.coverOneParameter (MonoidHom.id G) (R.adjoint (k : G)⁻¹ (-X))
        (Multiplicative.ofAdd t) = (R.exp (t • X))⁻¹ * k := by
    rw [RealReductiveGroup.coverOneParameter, oneParameterLift_id_apply, ← map_smul,
      R.exp_adjoint_apply, smul_neg, R.exp_neg, inv_inv]
    group
  simpa only [h₀, he] using (hd (R.adjoint (k : G)⁻¹ (-X)) [] k).differentiableAt

/-- Infinitesimal change of height in the direction of left translation. -/
def heightSpeed (P : ParabolicPair R) (X : R.lieAlgebra) (k : R.maximalCompact) :
    Dual ℂ P.ComplexDual where
  toFun η := deriv (fun t : ℝ => η (P.iwasawaHeight ((R.exp (t • X))⁻¹ * k))) 0
  map_add' η ζ := ((height_line_diff η X k).hasDerivAt.add
    (height_line_diff ζ X k).hasDerivAt).deriv
  map_smul' c η := ((height_line_diff η X k).hasDerivAt.const_mul c).deriv

variable (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (x : P.ComplexDual)

theorem hasDerivAt_ind_compact (X : R.lieAlgebra) (F : P.normalizedInductionSmooth σ x)
    (k : R.maximalCompact) :
    HasDerivAt (fun t : ℝ => F.val ((R.exp (t • X))⁻¹ * k))
      ((P.smoothInductionDerivative σ x X F).val k) 0 := by
  exact (ContinuousMap.evalCLM ℝ k).hasFDerivAt.comp_hasDerivAt 0
    (P.smoothInductionWord_hasDerivAt σ x X F [])

/-- Infinitesimal translation as a linear endomorphism of smooth sections. -/
def indDerivative (X : R.lieAlgebra) : End ℂ (P.normalizedInductionSmooth σ x) where
  toFun := P.smoothInductionDerivative σ x X
  map_add' F F' := by
    apply ext_compact
    intro k
    exact (hasDerivAt_ind_compact σ x X (F + F') k).unique
      ((hasDerivAt_ind_compact σ x X F k).add (hasDerivAt_ind_compact σ x X F' k))
  map_smul' c F := by
    apply ext_compact
    intro k
    exact (hasDerivAt_ind_compact σ x X (c • F) k).unique
      ((hasDerivAt_ind_compact σ x X F k).const_smul c)

theorem continuous_indDerivative (X : R.lieAlgebra) :
    Continuous[P.smoothInductionTopology σ x, P.smoothInductionTopology σ x]
      (indDerivative σ x X) :=
  P.continuous_smoothInductionDerivative σ x X

theorem indDerivative_flatTransport_compact (ν : P.ComplexDual) (X : R.lieAlgebra)
    (F : P.normalizedInductionSmooth σ x) (k : R.maximalCompact) :
    (indDerivative σ ν X (flatTransport σ x ν F)).val k =
      heightSpeed P X k (x - ν) • F.val k + (indDerivative σ x X F).val k := by
  have hd := (height_line_diff (x - ν) X k).hasDerivAt.cexp.fun_smul
    (hasDerivAt_ind_compact σ x X F k)
  simp only [zero_smul, R.exp_zero, inv_one, one_mul, P.iwasawaHeight_compact,
    map_zero, Complex.exp_zero, one_smul] at hd
  rw [add_comm]
  exact (hasDerivAt_ind_compact σ ν X (flatTransport σ x ν F) k).unique hd

/-- The linear part of the derivative in the fixed picture with base point `x`. -/
def indDerivativeVariation (X : R.lieAlgebra) (F : P.normalizedInductionSmooth σ x) :
    P.ComplexDual →ₗ[ℂ] P.normalizedInductionSmooth σ x where
  toFun η := flatTransport σ (x + η) x
    (indDerivative σ (x + η) X (flatTransport σ x (x + η) F)) - indDerivative σ x X F
  map_add' η ζ := by
    apply ext_compact
    intro k
    simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
      flatTransport_compact, indDerivative_flatTransport_compact,
      add_sub_cancel_right, sub_add_cancel_left, map_neg, map_add, add_smul, neg_add]
  map_smul' c η := by
    apply ext_compact
    intro k
    simp only [RingHom.id_apply, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul, Pi.smul_apply,
      flatTransport_compact, indDerivative_flatTransport_compact, add_sub_cancel_right,
      sub_add_cancel_left, map_neg, map_smul, smul_neg, neg_smul, smul_smul, smul_eq_mul]

theorem indDerivative_flatTransport (ν : P.ComplexDual) (X : R.lieAlgebra)
    (F : P.normalizedInductionSmooth σ x) :
    indDerivative σ ν X (flatTransport σ x ν F) =
      flatTransport σ x ν (indDerivativeVariation σ x X F (ν - x) + indDerivative σ x X F) := by
  simp only [indDerivativeVariation, LinearMap.coe_mk, AddHom.coe_mk,
    sub_add_cancel, flatTransport_trans]
  rw [show x + (ν - x) = ν by abel, flatTransport_self]

theorem map_indDerivative {Q : ParabolicPair R}
    (τ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup) (y : Q.ComplexDual)
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (A : (Ind P σ x).IntertwiningMap (Ind Q τ y))
    (hA : Continuous[P.smoothInductionTopology σ x, Q.smoothInductionTopology τ y] A)
    (X : R.lieAlgebra) (F : P.normalizedInductionSmooth σ x) :
    A (indDerivative σ x X F) = indDerivative τ y X (A F) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ y) := Q.smoothInductionTopology τ y
  let ρ := Q.smoothInductionFrechet τ y hτ
  have hd : HasLieDerivativeFrechet R ρ X (A F) (A (indDerivative σ x X F)) := by
    refine ((hA.tendsto (indDerivative σ x X F)).comp
      (P.hasLieDerivative_smoothInduction σ x hσ X F)).congr ?_
    intro t
    change A ((↑t⁻¹ : ℂ) • (Ind P σ x (R.exp (t • X)) F - F)) =
      (↑t⁻¹ : ℂ) • (Ind Q τ y (R.exp (t • X)) (A F) - A F)
    rw [map_smul, map_sub, A.isIntertwining]
  exact hd.lieDerivativeFrechet_eq.symm.trans
    (Q.hasLieDerivative_smoothInduction τ y hτ X (A F)).lieDerivativeFrechet_eq

section Families

variable {Z : Type i} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Finite sums of flat sections with entire scalar coefficients. -/
inductive FlatCombination (p : Z → P.ComplexDual) :
    (∀ z, P.normalizedInductionSmooth σ (p z)) → Prop
  | flat {y : P.ComplexDual} (F : P.normalizedInductionSmooth σ y) :
      FlatCombination p (fun z => flatTransport σ y (p z) F)
  | add {F H} (hF : FlatCombination p F) (hH : FlatCombination p H) :
      FlatCombination p (fun z => F z + H z)
  | smul {F} {c : Z → ℂ} (hc : Differentiable ℂ c) (hF : FlatCombination p F) :
      FlatCombination p (fun z => c z • F z)

namespace FlatCombination

variable {σ} {p : Z → P.ComplexDual}

theorem sum {ι : Type*} (s : Finset ι)
    (F : ι → ∀ z, P.normalizedInductionSmooth σ (p z))
    (hF : ∀ i, FlatCombination σ p (F i)) :
    FlatCombination σ p (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using
      (flat (σ := σ) (p := p) (0 : P.normalizedInductionSmooth σ 0))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

theorem variation (hp : Differentiable ℂ p) (x : P.ComplexDual)
    (L : P.ComplexDual →ₗ[ℂ] P.normalizedInductionSmooth σ x) :
    FlatCombination σ p (fun z => flatTransport σ x (p z) (L (p z - x))) := by
  let := (ComplexDual.coordinates P).symm.finiteDimensional
  let e := Module.finBasis ℂ P.ComplexDual
  have he (z : Z) : flatTransport σ x (p z) (L (p z - x)) =
      ∑ i, e.coord i (p z - x) • flatTransport σ x (p z) (L (e i)) := by
    conv_lhs => rw [← e.sum_repr (p z - x)]
    simp only [map_sum, map_smul, Basis.coord_apply]
  simp_rw [he]
  apply sum
  intro i
  exact smul ((e.coord i).toContinuousLinearMap.differentiable.comp (hp.sub_const x)) (flat _)

/-- All finite iterates of infinitesimal translation stay in the entire span of the flats. -/
theorem derivative {F} (hF : FlatCombination σ p F) (hp : Differentiable ℂ p)
    (X : R.lieAlgebra) :
    FlatCombination σ p (fun z => indDerivative σ (p z) X (F z)) := by
  induction hF with
  | @flat y H =>
    simp_rw [indDerivative_flatTransport, map_add]
    exact (variation hp y (indDerivativeVariation σ y X H)).add (flat _)
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | smul hc _ h =>
    simp only [map_smul]
    exact smul hc h

theorem differentiableOn {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {F} (hF : FlatCombination σ p F) {U : Set Z}
    (L : ∀ z, P.normalizedInductionSmooth σ (p z) →ₗ[ℂ] B)
    (hL : ∀ {y} (H : P.normalizedInductionSmooth σ y),
      DifferentiableOn ℂ (fun z => L z (flatTransport σ y (p z) H)) U) :
    DifferentiableOn ℂ (fun z => L z (F z)) U := by
  induction hF with
  | flat H => exact hL H
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | smul hc _ h =>
    simp only [map_smul]
    exact hc.differentiableOn.smul h

end FlatCombination
end Families

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
