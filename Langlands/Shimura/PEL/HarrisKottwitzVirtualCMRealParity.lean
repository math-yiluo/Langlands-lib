import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMCharacter

/-! # The parity of the real norm test -/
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

/-- The parity test summing Hodge and CM multiplicities on the same section. -/
def RealParity {E K M : Type} [Field E] [NumberField E] [Field K] [Field M]
    [NumberField M] [IsCMField M] [Algebra K M] [Module.Finite K M]
    (Φ : (E →+* ℝ) → (K →+* ℂ)) (h : (K →+* ℂ) → ℕ) (Ψ : CMType M) : Prop :=
  Even (∑ τ : E →+* ℝ, (h (Φ τ) + cmMultiplicity Ψ (Φ τ)))

private theorem norm_real {E : Type} [Field E] [NumberField E] [IsTotallyReal E] (x : E) :
    (Algebra.norm ℚ x : ℝ) = ∏ τ : E →+* ℝ, τ x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, Complex.ofReal_prod, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact (Fintype.prod_equiv ((TotallyReal.realComplexEmbeddings E).trans
    (RingHom.equivRatAlgHom E ℂ)) _ _ (fun _ => rfl)).symm

private theorem norm_sign {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    (n : ℕ) (he : Even (Module.finrank ℚ E * n)) (x : E) (m : (E →+* ℝ) → ℕ)
    (hx : ∀ τ : E →+* ℝ, ∃ r : ℝ, 0 < r ∧ τ x = r * (-1 : ℝ) ^ (n + m τ)) :
    0 < (Algebra.norm ℚ x : ℝ) ↔ Even (∑ τ, m τ) := by
  choose r hr hh using hx
  have hc : Fintype.card (E →+* ℝ) = Module.finrank ℚ E :=
    (Fintype.card_congr (TotallyReal.realComplexEmbeddings E)).trans
      (NumberField.Embeddings.card E ℂ)
  have hp : 0 < ∏ τ, r τ := Finset.prod_pos (fun τ _ => hr τ)
  rw [norm_real, Finset.prod_congr rfl (fun τ _ => hh τ), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    hc, smul_eq_mul, pow_add, he.neg_one_pow, one_mul]
  rcases Nat.even_or_odd (∑ τ, m τ) with h | h
  · rw [h.neg_one_pow, mul_one]; exact iff_of_true hp h
  · rw [h.neg_one_pow, mul_neg_one]; exact iff_of_false (by linarith) (Nat.not_even_iff_odd.mpr h)

private theorem real_norm_iff (L : Type) [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L] (a : ℚˣ) :
    IsRationalTensorNorm L ℝ a.val ↔ 0 < (a.val : ℝ) := by
  let e : (ℝ ⊗[ℚ] L) ≃ₐ[ℝ] ℂ := FiniteUnitary.realCenterEquiv (algebraMap ℚ ℝ)
  constructor
  · rintro ⟨z, hz⟩
    rw [← Algebra.norm_eq_of_algEquiv e, Algebra.norm_complex_apply, eq_ratCast] at hz
    rw [← hz]
    exact Complex.normSq_pos.mpr ((map_ne_zero_iff e e.injective).mpr z.ne_zero)
  · intro h
    let u := Units.mk0 (Real.sqrt (a.val : ℝ)) (Real.sqrt_pos.mpr h).ne'
    refine ⟨Units.map (algebraMap ℝ (ℝ ⊗[ℚ] L)).toMonoidHom u, ?_⟩
    change Algebra.norm ℝ (algebraMap ℝ (ℝ ⊗[ℚ] L) (Real.sqrt (a.val : ℝ))) = _
    rw [Algebra.norm_algebraMap, Module.finrank_baseChange,
      Algebra.IsQuadraticExtension.finrank_eq_two, Real.sq_sqrt h.le, eq_ratCast]

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "S" => D.similitudeSubfield γ
theorem evenAt_real_iff (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hell : IsElliptic D γ) (F : RealHodgeFrame D γ C) (hΦ : IsCMSection E K Φ)
    (b : VirtualChange (D := D) γ) (he : Even (Module.finrank ℚ E * n))
    (L : Type) [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] :
    let eval := fun i : (S) →+* ℂ => realEmbedding (M := ↥(S)) i F.J
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD γ hell
    ∀ Ψ : CMType (S), (∀ i : (S) →+* ℂ, ∃ r : ℝ, 0 < r ∧
      i b.val.val * eval i = (r : ℂ) * (if i ∈ Ψ then -Complex.I else Complex.I)) →
    (b.EvenAt L ℝ 1 ↔ RealParity Φ C.hodgeFunction Ψ) := by
  have hh := realComponent_sign D γ C hD hreg hell F hΦ b
  intro eval
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ hell
  intro Ψ hs
  rw [VirtualChange.evenAt_normUnit hD, real_norm_iff]
  let d := (VirtualChange.fixedUnit hD b).val
  change 0 < (Algebra.norm ℚ d : ℝ) ↔ _
  rw [← Algebra.norm_norm (R := ℚ) («S» := E) (a := d)]
  apply norm_sign n he _ (fun τ => C.hodgeFunction (Φ τ) + cmMultiplicity Ψ (Φ τ))
  intro τ
  rw [← add_assoc]
  exact hh τ Ψ hs

open Langlands.AbelianScheme Langlands.PrimeLocalIntegers
open HarrisTaylorCMWeilLevel.InitialPolarization

set_option maxRecDepth 8000 in
/-- The row identity for the lifted polarization gives a virtual change with
value `c * b` and computes its real norm class. -/
theorem exists_realParity_change (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (hell : IsElliptic D γ) (hΦ : IsCMSection E K Φ) (he : Even (Module.finrank ℚ E * n))
    (L : Type) [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    (a : Aˣ) (ha : diagonalFunctional D γ C a.val ≠ 0) (b : VirtualChange (D := D) γ)
    {p : ℕ} [Fact p.Prime] {θ : ℂ ≃+* PadicAlgCl p} {r : ℕ} :
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD γ hell
    ∀ {g : S} (T : VirtualCMModel θ r g) (u : ComplexExponentialSystem)
      (f : u.RegularPeriodFrame T.complexAction)
      (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice)
      (H : CMTraceBasis (S)) (c : S), c ≠ 0 →
      (∀ x : S, averageForm (u.normalizedRegularForm T.complexAction f Ω) H 1 (c * (x * b.val.val)) =
        diagonalFunctional D γ C a.val x) →
      ∃ d : VirtualChange (D := D) γ, d.val.val = c * b.val.val ∧
        (d.EvenAt L ℝ 1 ↔ RealParity Φ C.hodgeFunction T.Φ) := by
  obtain ⟨F⟩ := nonempty_realHodgeFrame D γ C hD hreg hell
  have htest := evenAt_real_iff D γ C hD hreg hell F hΦ
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ hell
  intro g T u f Ω H c hc h
  obtain ⟨hc', hs⟩ := diagonal_sign D γ C hD hreg hell F a ha b u T.complexAction f Ω H c h
  have hfix : D.rationalInvolution c.val = c.val := by
    let τ : (S) →+* ℂ := Classical.choice inferInstance
    have ht : D.similitudeSubfieldInvolution γ hD c = c := by
      apply τ.injective
      rw [virtualReferenceConjugation D C hD γ hell, ← IsCMField.complexEmbedding_complexConj, hc']
    exact congrArg Subtype.val ht
  let d : VirtualChange (D := D) γ := ⟨Units.mk0 c hc * b.val, by
    change D.rationalInvolution (c.val * b.value) = c.val * b.value
    rw [D.rationalInvolution.apply_mul, hfix, show D.rationalInvolution b.value = b.value from b.property]
    exact congrArg (fun x : S => x.val) (mul_comm b.val.val c)⟩
  refine ⟨d, rfl, htest d he L T.Φ ?_⟩
  intro i
  obtain ⟨s, hs₀, hi⟩ := hs i
  exact ⟨s, hs₀, hi.trans (congrArg (fun z : ℂ => (s : ℂ) * z) (T.periodSign u f i))⟩

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
