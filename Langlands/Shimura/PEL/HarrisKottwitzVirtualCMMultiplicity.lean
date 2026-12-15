import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealComponent
import Langlands.Shimura.PEL.HarrisKottwitzVirtualNormRatio

/-! # CM multiplicities and the sign in a real chart -/
noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace VirtualForms
open scoped Classical
open Langlands.Global Langlands.CentralDivision

/-- Number of members of a CM type extending the selected embedding. -/
def cmMultiplicity {K M : Type} [Field K] [Field M] [NumberField M] [IsCMField M]
    [Algebra K M] [Module.Finite K M] (Ψ : CMType M) (φ : K →+* ℂ) : ℕ :=
  letI := φ.toAlgebra
  ∑ i : M →ₐ[K] ℂ, if i.toRingHom ∈ Ψ then 1 else 0

private theorem prod_sign {I : Type} [Fintype I] (n h : ℕ) (hn : Fintype.card I = n)
    (m : I → Prop) (a b : I → ℂ) (d : ℝ) (ha : ∏ i, a i = (d : ℂ))
    (hb : ∏ i, b i = (-Complex.I) ^ n * (-1 : ℂ) ^ h)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ a i * b i =
      (r : ℂ) * (if m i then -Complex.I else Complex.I)) :
    ∃ r : ℝ, 0 < r ∧ d = r * (-1 : ℝ) ^ (n + h + ∑ i, if m i then 1 else 0) := by
  choose r hr he using hs
  refine ⟨∏ i, r i, Finset.prod_pos (fun i _ => hr i), ?_⟩
  have he' (i : I) : a i * b i = (r i : ℂ) *
      ((-1 : ℂ) ^ (if m i then 1 else 0 : ℕ) * Complex.I) := by
    rw [he]; split_ifs <;> simp
  have H := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => he' i)
  rw [Finset.prod_mul_distrib, ha, hb, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, hn] at H
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_prod, pow_add]
  have hn' : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hh : (-1 : ℂ) ^ h * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  apply mul_right_cancel₀ (show (-Complex.I) ^ n * (-1 : ℂ) ^ h ≠ 0 by simp)
  rw [H, neg_eq_neg_one_mul Complex.I, mul_pow]
  linear_combination - (∏ i, (r i : ℂ)) * (-1 : ℂ) ^ (∑ i, if m i then 1 else 0 : ℕ) *
    Complex.I ^ n * ((-1 : ℂ) ^ h) ^ 2 * hn' -
    (∏ i, (r i : ℂ)) * (-1 : ℂ) ^ (∑ i, if m i then 1 else 0 : ℕ) * Complex.I ^ n * hh

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "S" => D.similitudeSubfield γ

theorem realComponent_sign (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hell : IsElliptic D γ) (F : RealHodgeFrame D γ C) (hΦ : IsCMSection E K Φ)
    (b : VirtualChange (D := D) γ) (τ : E →+* ℝ) :
    let eval := fun i : (S) →+* ℂ => realEmbedding (M := ↥(S)) i F.J
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD γ hell
    ∀ Ψ : CMType (S), (∀ i : (S) →+* ℂ, ∃ r : ℝ, 0 < r ∧
      i b.val.val * eval i = (r : ℂ) * (if i ∈ Ψ then -Complex.I else Complex.I)) →
    ∃ r : ℝ, 0 < r ∧ τ (Algebra.norm E (VirtualChange.fixedUnit hD b).val) =
      r * (-1 : ℝ) ^ (n + C.hodgeFunction (Φ τ) + cmMultiplicity Ψ (Φ τ)) := by
  intro eval
  have hf := realComponent_det D γ C hD hreg τ F.J
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ hell
  let := (Φ τ).toAlgebra
  intro Ψ hs
  have hn : Fintype.card ((S) →ₐ[K] ℂ) = n := by
    rw [AlgHom.card_of_splits K (S) ℂ (fun _ => IsAlgClosed.splits _)]
    let := D.central
    let := D.simple
    let := D.divisionRingOfIsDivision hD
    let x := (D.rationalInvolution.underlyingUnit γ : A)
    have hx : Module.finrank K S = (minpoly K x).natDegree :=
      residueGeneratorSubalgebra_finrank K A x
    rw [hx, minpoly_eq_reducedCharpoly_of_separable x hreg, reducedCharpoly_natDegree,
      reducedDegree, D.dimension, pow_two, Nat.sqrt_eq]
  refine prod_sign n _ hn (fun i => i.toRingHom ∈ Ψ) (fun i => i b.val.val)
    (fun i => eval i.toRingHom) _ ?_ (hf.symm.trans (F.det D γ C hΦ τ))
    (fun i => hs i.toRingHom)
  let d := (VirtualChange.fixedUnit hD b).val
  have he : (τ (Algebra.norm E d) : ℂ) = (Φ τ) (algebraMap E K (Algebra.norm E d)) :=
    DFunLike.congr_fun (hΦ τ).symm _
  rw [he, VirtualChange.norm_fixed hD d]
  exact (Algebra.norm_eq_prod_embeddings K ℂ d.val).symm

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
