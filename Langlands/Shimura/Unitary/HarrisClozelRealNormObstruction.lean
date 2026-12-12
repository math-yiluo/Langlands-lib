import Langlands.Shimura.Unitary.HarrisClozelNonsplitNormEmbedding
import Langlands.Shimura.Unitary.HarrisClozelSplitNormConjugacy
import Langlands.Shimura.Unitary.HarrisClozelPlaceRepresentatives

/-! # A real obstruction to unitary conjugacy of regular norms -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.HarrisClozel

open AlgebraInvolution FiniteUnitary

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] [FiniteDimensional E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The image of `a` in the real chart has no conjugate in its unitary subgroup. -/
def HasRealNormObstruction (a : Aˣ) (τ : E →+* ℝ) : Prop :=
  ∀ u₀ : (realFactorInvolution D C τ).unitary,
    ¬ IsConj (realFactorPoint D C a τ) u₀.val

private theorem exists_real_conj_of_no_obstruction (a : Aˣ) (τ : E →+* ℝ)
    (h : ¬ HasRealNormObstruction D C a τ) :
    letI : Algebra E ℝ := τ.toAlgebra
    ∃ x : (ℝ ⊗[E] A)ˣ, x⁻¹ * baseChangeUnit ℝ a * x ∈ (D.involution.baseChange ℝ).unitary := by
  let _ : Algebra E ℝ := τ.toAlgebra
  unfold HasRealNormObstruction at h
  push Not at h
  obtain ⟨u₀, hu₀⟩ := h
  obtain ⟨y, hy⟩ := isConj_iff.mp hu₀
  obtain ⟨u, rfl⟩ := (realChartUnitary D C τ).surjective u₀
  let e := realChartUnits D C τ
  refine ⟨e.symm y⁻¹, ?_⟩
  have he : (e.symm y⁻¹)⁻¹ * baseChangeUnit ℝ a * e.symm y⁻¹ = u.val := by
    apply e.injective
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, e.apply_symm_apply, inv_inv]
    rw [realChartUnits_point]
    exact hy
  rw [he]
  exact u.property

variable (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))]

private theorem hasRegularNormUnitaryEmbeddingAt_infinite (w : NumberField.InfinitePlace E)
    (h : ∀ τ, ¬ HasRealNormObstruction D C (D.involution.twistedNorm δ) τ) :
    HasRegularNormUnitaryEmbeddingAt D.toSecondKindInvolution δ w.Completion := by
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)
  let τ : E →+* ℝ := e.toRingHom.comp (algebraMap E w.Completion)
  let _ : Algebra E ℝ := τ.toAlgebra
  let f : ℝ →ₐ[E] w.Completion :=
    { e.symm.toRingHom with commutes' := fun a => e.symm_apply_apply _ }
  let g := changeCoefficients (A := A) f
  let G := Units.map g.toMonoidHom
  let a := D.involution.twistedNorm δ
  obtain ⟨x, hx⟩ := exists_real_conj_of_no_obstruction D C a τ (h τ)
  apply hasRegularNormUnitaryEmbeddingAt_of_unitaryConj D.toSecondKindInvolution δ w.Completion (G x)
  have ha : G (baseChangeUnit ℝ a) = baseChangeUnit w.Completion a := by
    apply Units.ext
    change changeCoefficients f ((1 : ℝ) ⊗ₜ[E] (a : A)) = (1 : w.Completion) ⊗ₜ[E] (a : A)
    rw [changeCoefficients_tmul, _root_.map_one]
  rw [← ha, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul]
  let z := x⁻¹ * baseChangeUnit ℝ a * x
  apply ((D.involution.baseChange w.Completion).mem_unitary_iff (G z)).mpr
  change g z.val * D.involution.baseChange w.Completion (g z.val) = 1
  rw [← D.involution.changeCoefficients_involution, ← _root_.map_mul,
    ((D.involution.baseChange ℝ).mem_unitary_iff z).mp hx, _root_.map_one]

/-- For a regular twisted norm with no rational conjugate in the unitary group,
some real chart has no unitary conjugate either, provided every nonsplit finite
place is quasi-split. -/
theorem exists_realNormObstruction_of_no_unitary_conj
    (hqs : ∀ v : Langlands.Global.FinitePlace E, ¬ IsSplitPlace E F v →
      IsQuasiSplitAt D.toSecondKindInvolution n v)
    (hn : ∀ x : Aˣ, x⁻¹ * D.involution.twistedNorm δ * x ∉ D.involution.unitary) :
    ∃ τ, HasRealNormObstruction D C (D.involution.twistedNorm δ) τ := by
  by_contra! h
  have hloc : HasLocalRegularNormUnitaryEmbeddings D.toSecondKindInvolution δ := by
    rintro (w | v)
    · exact hasRegularNormUnitaryEmbeddingAt_infinite D C δ w h
    · by_cases hv : IsSplitPlace E F v
      · exact hasRegularNormUnitaryEmbeddingAt_split D v hv δ
      · exact hasRegularNormUnitaryEmbeddingAt_nonsplit D δ v hv (hqs v hv)
  obtain ⟨x, u, hu⟩ := exists_unitary_conj_of_localRegularNormUnitaryEmbeddings
    D.toSecondKindInvolution δ hloc
  apply hn x
  rw [hu]
  exact u.property

end Langlands.Shimura.HarrisClozel
