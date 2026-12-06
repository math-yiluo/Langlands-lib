import Langlands.Shimura.Unitary.HarrisTensorPolynomialCoinduction

/-! # Determining tensor polynomial coinduced vectors by compact evaluation -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.BGChase
open Langlands.Archimedean.RankOneQuadric MvPolynomial UniversalEnvelopingAlgebra
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {d : I} {r : ℕ}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {σ : harrisWittLevi d r →ₗ⁅ℂ⁆ Module.End ℂ E}
  {τ : Representation ℂ (Matrix.unitaryGroup (Fin r) ℂ) E}

local notation "J" => Fin (r + 1)
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "K" => Matrix.unitaryGroup J ℂ
local notation "P" => MvPolynomial (J ⊕ J) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "𝔨₊" => harrisPositiveBlockLieAlgebra d r

private theorem scalarPolynomialLie_positiveCompact (parameter : Bool → ℂ) (X : Matrix J J ℂ) :
    harrisScalarPolynomialLie d r parameter (harrisPositiveCompactLie d r X) =
      projectiveLie parameter (projectiveCompactBlock X) := by
  have hs (i : J) : (harrisProjectiveIndex r).symm (some i) = i.castSucc := by
    rw [← harrisProjectiveIndex_castSucc r i, Equiv.symm_apply_apply]
  have hz : (harrisProjectiveIndex r).symm none = Fin.last (r + 1) :=
    finSuccEquiv'_symm_none _
  change projectiveLie parameter (Matrix.reindex (harrisProjectiveIndex r) (harrisProjectiveIndex r)
    ((harrisPositiveCompactLie d r X).matrices d)) = _
  congr 1
  rw [harrisPositiveCompactLie_matrices, Pi.single_eq_same]
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [Matrix.reindex_apply, hs, hz, projectiveCompactBlock]

namespace HarrisPolynomialCoefficient

variable (C : HarrisPolynomialCoefficient d r σ τ)

private theorem hasDerivAt_compactPolynomialEval (k : K) (γ : ℝ → K) (X : Matrix J J ℂ)
    (hX : star X = -X) (hγ0 : γ 0 = 1)
    (hγ : ∀ i j, HasDerivAt (fun t => (γ t : Matrix J J ℂ) i j) (X i j) 0)
    (z : P ⊗[ℂ] C.Space) (ℓ : E →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (C.compactPolynomialEval (k * γ t) z))
      (ℓ (C.compactPolynomialEval k (C.polynomialLie (harrisPositiveCompactLie d r X) z))) 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul p v =>
    have h₁ := hasDerivAt_aeval_compactOrbit 0 k γ X hX hγ0 hγ C.parameter p
    rw [← scalarPolynomialLie_positiveCompact (d := d)] at h₁
    have h₂ := C.compact_differential γ X hX hγ0 hγ v
      ((ℓ.comp C.project).comp (C.compact k))
    have h₂' : HasDerivAt (fun t => ℓ (C.project (C.compact (k * γ t) v)))
        (ℓ (C.project (C.compact k (C.lie (harrisPositiveCompactLie d r X) v)))) 0 := by
      refine h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      change ℓ (C.project (C.compact (k * γ t) v)) =
        ℓ (C.project (C.compact k (C.compact (γ t) v)))
      rw [map_mul, Module.End.mul_apply]
    have h := h₁.fun_mul h₂'
    simpa only [compactPolynomialEval_tmul, polynomialLie, tensorLie_tmul, map_add, map_smul,
      smul_eq_mul, hγ0, mul_one] using h
  | add z z' hz hz' =>
    simpa only [map_add] using hz.fun_add hz'

variable (ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V)
  (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V) (q : V →ₗ[ℂ] E)

private def matching (v : V) (z : P ⊗[ℂ] C.Space) : Prop :=
  ∀ k : K, q (ρ (harrisPositiveCompact d r k) v) = C.compactPolynomialEval k z

private theorem matching_skew (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (v : V) (z : P ⊗[ℂ] C.Space) (h : C.matching ρ q v z)
    (X : Matrix J J ℂ) (hX : star X = -X) :
    C.matching ρ q (π (harrisPositiveCompactLie d r X) v)
      (C.polynomialLie (harrisPositiveCompactLie d r X) z) := by
  intro k
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub]
  apply sub_eq_zero.mpr
  let γ (t : ℝ) : K := skewExp (t • X) (star_real_smul_of_skew hX t)
  have ht := isHarrisTangent_harrisPositiveCompact d r γ X
    (skewExp_zero_smul hX) (hasDerivAt_skewExp_entry hX)
  have hv := hgk.2.2.1 (fun t => harrisPositiveCompact d r (γ t))
    (harrisPositiveCompactLie d r X) ht v ((ℓ.comp q).comp (ρ (harrisPositiveCompact d r k)))
  have hp := C.hasDerivAt_compactPolynomialEval k γ X hX (skewExp_zero_smul hX)
    (hasDerivAt_skewExp_entry hX) z ℓ
  have hfun : (fun t => (ℓ.comp q).comp (ρ (harrisPositiveCompact d r k))
      (ρ (harrisPositiveCompact d r (γ t)) v)) = fun t => ℓ (C.compactPolynomialEval (k * γ t) z) := by
    funext t
    change ℓ (q (ρ (harrisPositiveCompact d r k) (ρ (harrisPositiveCompact d r (γ t)) v))) = _
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, h (k * γ t)]
  rw [hfun] at hv
  exact hv.unique hp

private theorem matching_compact (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (v : V) (z : P ⊗[ℂ] C.Space) (h : C.matching ρ q v z) (X : Matrix J J ℂ) :
    C.matching ρ q (π (harrisPositiveCompactLie d r X) v)
      (C.polynomialLie (harrisPositiveCompactLie d r X) z) := by
  let Y : Matrix J J ℂ := skewAdjointPart ℝ X
  let H : Matrix J J ℂ := selfAdjointPart ℝ X
  let Z := (-Complex.I) • H
  have hY : star Y = -Y := skewAdjoint.mem_iff.mp (skewAdjointPart ℝ X).2
  have hH : star H = H := selfAdjoint.mem_iff.mp (selfAdjointPart ℝ X).2
  have hZ : star Z = -Z := by simp [Z, star_smul, hH, neg_smul]
  have hdec : X = Y + Complex.I • Z := by
    rw [show Complex.I • Z = H by simp [Z, smul_smul, Complex.I_mul_I]]
    exact (StarModule.selfAdjointPart_add_skewAdjointPart ℝ X).symm.trans (add_comm H Y)
  have hy := C.matching_skew ρ π q hgk v z h Y hY
  have hz := C.matching_skew ρ π q hgk v z h Z hZ
  intro k
  rw [hdec]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hy k, hz k]

private theorem matching_enveloping (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (u : U 𝔨₊) (v : V) (z : P ⊗[ℂ] C.Space) (h : C.matching ρ q v z) :
    C.matching ρ q (lift ℂ (π.comp (𝔨₊).incl) u v) (lift ℂ (C.polynomialLie.comp (𝔨₊).incl) u z) := by
  induction u using envInduction generalizing v z with
  | algebraMap c =>
    intro k
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, h k]
  | ι X =>
    obtain ⟨Y, hY⟩ : ∃ Y : Matrix J J ℂ, harrisPositiveCompactLie d r Y = (X : 𝔤) := X.2
    rw [lift_ι_apply, lift_ι_apply]
    change C.matching ρ q (π (X : 𝔤) v) (C.polynomialLie (X : 𝔤) z)
    rw [← hY]
    exact C.matching_compact ρ π q hgk v z h Y
  | mul u w hu hw =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact hu _ _ (hw _ _ h)
  | add u w hu hw =>
    intro k
    simp only [map_add, LinearMap.add_apply, hu _ _ h k, hw _ _ h k]

private theorem lift_comp_positiveBlock {W : Type*} [AddCommGroup W] [Module ℂ W]
    (δ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W) :
    (lift ℂ δ).comp (LieEnvelopingEquiv.map (𝔨₊).incl) = lift ℂ (δ.comp (𝔨₊).incl) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change lift ℂ δ (LieEnvelopingEquiv.map (𝔨₊).incl (ι ℂ X)) = lift ℂ (δ.comp (𝔨₊).incl) (ι ℂ X)
  rw [LieEnvelopingEquiv.map_generator, lift_ι_apply, lift_ι_apply]
  rfl

/-- Two coinduced vectors with matching compact evaluations, one supplied
by the coefficient polynomial model, agree. -/
theorem coinduction_eq_of_compactPolynomialEval
    (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hq : ∀ X : 𝔩, ∀ v, q (π (X : 𝔤) v) = σ X (q v))
    (hN : ∀ Y : N, ∀ v, q (π (Y : 𝔤) v) = 0)
    (v : V) (z : P ⊗[ℂ] C.Space)
    (h : ∀ k : K, q (ρ (harrisPositiveCompact d r k) v) = C.compactPolynomialEval k z) :
    toParabolicCoinduction (𝔩).incl N σ π q hq hN v = C.polynomialCoinduction z := by
  apply parabolicCoinduction_restrict_injective (𝔩).incl N 𝔨₊ σ
  · intro X
    obtain ⟨Y, Z, A, h⟩ := exists_harrisWitt_levi_add_positive_add_compactBlock d r X
    exact ⟨Y, Z, ⟨_, ⟨A, rfl⟩⟩, h⟩
  · apply LinearMap.ext
    intro u
    have he := C.matching_enveloping ρ π q hgk u v z h 1
    change q (ρ (harrisPositiveCompact d r 1) (lift ℂ (π.comp (𝔨₊).incl) u v)) =
      C.compactPolynomialEval 1 (lift ℂ (C.polynomialLie.comp (𝔨₊).incl) u z) at he
    rw [map_one, map_one, Module.End.one_apply, compactPolynomialEval_one,
      ← lift_comp_positiveBlock π, ← lift_comp_positiveBlock C.polynomialLie] at he
    exact he

end HarrisPolynomialCoefficient

end Langlands.Shimura
