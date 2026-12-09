import Langlands.Representation.Archimedean.MatrixProductRadialAnnihilator
import Langlands.Shimura.PEL.HarrisNormOneCharacterRadialEquations

/-! # Directional differential equations on regular Harris Cartan slices -/

noncomputable section

open Algebra Function MeasureTheory NumberField
open Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm Langlands.Archimedean
open Langlands.Geometry.Manifold
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gᵣ" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "S(" a ")" => (conjugationDifference I₁ a).ker
local notation "η(" a ")" => subspaceParameterProduct I₁ (G := G₁) S(a)
local notation "ρ" => normOneConjugatedMatrixRealization D C
local notation "e" => normOneConjugatedLieEquiv D C
local notation "unit" => Kostant.unit ℂ (fun _ : I => n)

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing

private def complexSliceMap (a : G₁) (s : Mˣ) : (ℂ ⊗[ℝ] S(a)) →ₗ[ℂ] M :=
  (e s).toLinearMap.comp ((sliceTangent (η(a))).toLinearMap.baseChange ℂ)

private theorem sliceTangent_eq_subtype (a : G₁) :
    sliceTangent (E := ↥𝔧) (η(a)) = S(a).subtypeL :=
  (hasMFDerivAt_subspaceParameterProduct I₁ (G := G₁) S(a)).mfderiv

private theorem complexSliceMap_commute (a : G₁) (s : Mˣ) (z : ℂ ⊗[ℝ] S(a)) :
    Commute (ρ s a) (complexSliceMap D C a s z) := by
  rw [complexSliceMap, sliceTangent_eq_subtype D C a]
  let Y := (S(a).subtype.baseChange ℂ) z
  change Commute (ρ s a) (e s Y)
  have hY : Y ∈ ((conjugationDifference I₁ a).baseChange ℂ).ker := by
    rw [Langlands.Algebra.BaseChangeEigenvectors.ker_baseChange]
    exact ⟨z, rfl⟩
  have hfix := LinearMap.mem_ker.mp hY
  rw [conjugationDifference, LinearMap.baseChange_sub, LinearMap.sub_apply,
    LinearMap.baseChange_id, LinearMap.id_apply] at hfix
  have hconj : normOneComplexTangentEquiv D C Y =
      normOneMatrixRealization D C a⁻¹ * normOneComplexTangentEquiv D C Y *
        normOneMatrixRealization D C a :=
    (congrArg (normOneComplexTangentEquiv D C) (sub_eq_zero.mp hfix).symm).trans (by
      have h := normOneComplexTangentEquiv_conjugation D C a⁻¹ Y
      rw [inv_inv] at h
      exact h)
  have hc : Commute (normOneMatrixRealization D C a) (normOneComplexTangentEquiv D C Y) := by
    change normOneMatrixRealization D C a * normOneComplexTangentEquiv D C Y =
      normOneComplexTangentEquiv D C Y * normOneMatrixRealization D C a
    conv_lhs => rw [hconj]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  exact hc.map (MulSemiringAction.toAlgEquiv ℂ M (ConjAct.toConjAct s))

omit [IsTotallyReal E] in
private theorem sum_diagonal_units (f : I → Fin n → ℂ) :
    (∑ b : I × Fin n, f b.1 b.2 • unit b.1 b.2 b.2) =
      fun v => Matrix.diagonal (f v) := by
  funext v
  ext i j
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single (v, i)]
    · simp [Kostant.unit]
    · rintro ⟨l, k⟩ _ hne
      by_cases hl : l = v
      · subst l
        have hk : k ≠ i := fun hk => hne (Prod.ext rfl hk)
        simp [Kostant.unit, hk]
      · simp [Kostant.unit, Pi.single_eq_of_ne (Ne.symm hl)]
    · simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    rintro ⟨l, k⟩ _
    by_cases hl : l = v
    · subst l
      have hk : ¬ (k = i ∧ k = j) := fun hk => hij (hk.1.symm.trans hk.2)
      simp [Kostant.unit, hk]
    · simp [Kostant.unit, Pi.single_eq_of_ne (Ne.symm hl)]

private theorem sum_slice_directions (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ)
    (ha : ρ s a = fun v => Matrix.diagonal (c v)) (hc : ∀ v, Injective (c v))
    (d : I → Fin n → ℂ ⊗[ℝ] S(a))
    (hd : ∀ v i, complexSliceMap D C a s (d v i) = unit v i i)
    (z : ℂ ⊗[ℝ] S(a)) :
    (∑ b : I × Fin n, complexSliceMap D C a s z b.1 b.2 b.2 • d b.1 b.2) = z := by
  have hinj : Injective (complexSliceMap D C a s) := by
    rw [complexSliceMap, sliceTangent_eq_subtype D C a]
    have hsub : Injective (S(a).subtype.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
    exact (e s).injective.comp hsub
  let Y := complexSliceMap D C a s z
  have hdiag (v : I) : Matrix.diagonal (fun i => Y v i i) = Y v := by
    have h := complexSliceMap_commute D C a s z
    rw [ha] at h
    have hv := h.map (Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) v)
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    rw [Matrix.diagonal_apply_ne _ hij]
    by_contra hne
    have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hv.eq
    change (Matrix.diagonal (c v) * Y v) i j = (Y v * Matrix.diagonal (c v)) i j at hentry
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Y v i j)] at hentry
    exact hij (hc v (mul_right_cancel₀ (Ne.symm hne) hentry))
  apply hinj
  rw [map_sum]
  simp only [map_smul, hd]
  exact (sum_diagonal_units (fun v i => Y v i i)).trans (funext hdiag)

/-- In every real direction on a Harris Cartan parameter space, one monic
constant-coefficient equation annihilates the Vandermonde-weighted character germ
at every regular parameter. -/
def HarrisNormOneCharacterDirectionalEquationsStatement : Prop :=
  ∀ (χ : Subgroup.center Gᵣ →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : Gᵣ → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ),
      (ρ s a = fun v => Matrix.diagonal (c v)) → (∀ v, Injective (c v)) →
      ∀ w : S(a),
        let L := matrixSliceWeight (e s) (η(a))
        let θ := fun y : S(a) => Θ (a * η(a) y).val
        ∃ p : Polynomial ℂ, p.Monic ∧
          ∀ x : S(a), IsRegularSemisimple D C (a * η(a) x).val →
            ∃ hx : ContDiffAt ℝ ∞ θ x,
              let ψ := (∏ v, Matrix.det (Matrix.vandermonde
                (fun i => matrixSliceCoordinateGerm x (L v i) (c v i)))) * ofFunction θ hx
              Polynomial.aeval (directional x w).toLinearMap p ψ = 0

theorem harrisNormOneCharacterDirectionalEquations :
    HarrisNormOneCharacterDirectionalEquationsStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hPχ hΘ a s c ha hc w
  obtain ⟨d, ζ, hd, heigen⟩ :=
    harrisNormOneCharacterRadialEquations D C χ μ hμ P Θ hP hPχ hΘ a s c ha hc
  let z : ℂ ⊗[ℝ] S(a) := 1 ⊗ₜ[ℝ] w
  let β (b : I × Fin n) := complexSliceMap D C a s z b.1 b.2 b.2
  let q : MvPolynomial (I × Fin n) ℂ := ∑ b, MvPolynomial.C (β b) * MvPolynomial.X b
  let ζ' (v : I) (j : Fin n) := ζ v (Fin.val j + 1)
  obtain ⟨p, hp, hJ⟩ := matrixProductRadialAnnihilator ζ' q
  refine ⟨p, hp, fun x hx => ?_⟩
  obtain ⟨hs, hψ⟩ := heigen x hx
  refine ⟨hs, ?_⟩
  intro ψ
  let Dₓ (b : I × Fin n) := (complexDirectional x (d b.1 b.2)).toLinearMap
  let Ev := matrixProductRadialSpectralEvaluation Dₓ
    (fun i j => complexDirectional_commute x (d i.1 i.2) (d j.1 j.2))
  have heval : Ev q = (directional x w).toLinearMap := by
    have hz := congrArg (fun y => (complexDirectional x y).toLinearMap)
      (sum_slice_directions D C a s c ha hc d hd z)
    change (complexDirectional x (∑ b : I × Fin n, β b • d b.1 b.2)).toLinearMap =
      (complexDirectional x (1 ⊗ₜ[ℝ] w)).toLinearMap at hz
    simp only [map_sum, map_smul, Derivation.coe_sum_linearMap, Derivation.coe_smul_linearMap,
      complexDirectional_tmul, one_smul] at hz
    simpa only [q, map_sum, map_mul, map_smul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Ev,
      matrixProductRadialSpectralEvaluation_X, Dₓ] using hz
  have hblock (v : I) (j : Fin n) :
      Ev (MvPolynomial.rename (Prod.mk v)
        (matrixRadialPolynomialSymbol ℂ (Fin.val j + 1))) ψ = ζ' v j • ψ := by
    dsimp only [Ev, ζ']
    rw [matrixProductRadialSpectralEvaluation_rename]
    exact hψ v (Fin.val j + 1)
  rw [← heval, Polynomial.aeval_algHom_apply Ev]
  exact matrixProductRadialEigenIdeal_annihilates ζ' Ev ψ hblock hJ

end Langlands.Shimura.KottwitzReal
