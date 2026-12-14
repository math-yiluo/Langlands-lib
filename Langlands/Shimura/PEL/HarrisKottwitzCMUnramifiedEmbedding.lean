import Langlands.Shimura.PEL.HarrisKottwitzCMAwayEmbedding
import Langlands.Algebra.CentralSimple.UnitaryTraceWittEmbeddingProof
import Langlands.Shimura.Unitary.ComplexMatrixSplitting
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries

/-! # The unramified local embedding of a CM Frobenius field -/

noncomputable section
open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.CentralSimple Langlands.GroupScheme.Quaternionic
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzUnramified FiniteUnitary PlaceTensor

/-- The same linear involution in the notation of the embedding theorems. -/
def embeddingInvolution {E B : Type} [Field E] [Ring B] [Algebra E B]
    (τ : AlgebraInvolution E B) : FirstKindInvolution E B :=
  ⟨τ.linear, τ.map_one, τ.map_mul, τ.involutive⟩

namespace CMFrobeniusField
private theorem maxWittAdjoint_entry {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    (σ : AlgebraInvolution R C) (n : ℕ) (M : Matrix (Fin n) (Fin n) C) (i j : Fin n) :
    maxWittAdjoint σ n M i j = σ (M j.rev i.rev) := by
  classical
  rw [maxWittAdjoint_formula, Matrix.mul_apply]
  have left (k : Fin n) :
      (maxWittGram C n * matrixTranspose σ n M) i k = σ (M k i.rev) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp [maxWittGram]
    · intro l _ hl
      simp [maxWittGram, Ne.symm hl]
    · simp
  simp_rw [left]
  rw [Finset.sum_eq_single j.rev]
  · simp [maxWittGram]
  · intro k _ hk
    have hrev : k.rev ≠ j := fun h => hk (by simpa using congrArg Fin.rev h)
    simp [maxWittGram, hrev]
  · simp

variable {E K S A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Field S] [NumberField S] [IsCMField S] [Algebra K S] [Module.Finite K S]
  [Algebra E S] [IsScalarTower E K S]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {r : Global.FinitePlace ℚ} {τ : SecondKindInvolution E K A}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "R" => FiniteCompletion ℚ r
private local instance (priority := 2000) (v : Global.FinitePlace ℚ) : Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

private theorem exists_trace (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Algebra E S] [IsScalarTower E K S]
    (h : Module.finrank K S = n) :
    ∃ ρ : S →ₐ[K] M, Function.Injective ρ ∧ ∀ s i j,
      ρ (IsCMField.complexConj S s) i j = cmConjugation E K (ρ s j.rev i.rev) := by
  let c := cmConjugation E K
  let c₀ := UnitaryTraceForm.involutionOfAlgEquiv c (cmConjugation_involutive E K)
  let σ := embeddingInvolution (frobeniusInvolution E K S)
  have he := unitaryTraceWittEmbedding E K S c (cmConjugation_involutive E K) σ
    (cmConjugation_ne_one E K) (frobeniusConj_center E)
  change ∃ ρ : S →ₐ[K] Matrix (Fin (Module.finrank K S)) (Fin (Module.finrank K S)) K,
    Function.Injective ρ ∧ ∀ x, ρ (σ x) = maxWittAdjoint c₀ (Module.finrank K S) (ρ x) at he
  rw [h] at he
  obtain ⟨ρ, hi, hρ⟩ := he
  refine ⟨ρ, hi, fun s i j => ?_⟩
  change ρ (σ s) i j = _
  rw [hρ, maxWittAdjoint_entry]
  rfl

private def matrixCharts (K : Type) [Field K] [NumberField K] (r : Global.FinitePlace ℚ) (n : ℕ) :
    PlaceCharts K (Matrix (Fin n) (Fin n) K) r n := fun w =>
  (ComplexMatrix.tensorAlgEquiv K (FiniteCompletion K w.1) K n).trans
    (Algebra.TensorProduct.rid K _ _).mapMatrix

omit [IsTotallyComplex K] in
private theorem chart_center (φ : PlaceCharts K A r n) (k : K) (w : FinitePlacesAbove K r) :
    chartEquiv φ ((1 : R) ⊗ₜ[ℚ] algebraMap K A k) w =
      Matrix.diagonal (fun _ => algebraMap K (FiniteCompletion K w.1) k) := by
  change φ w (placeTensorEquiv r A ((1 : R) ⊗ₜ[ℚ] algebraMap K A k) w) = _
  rw [placeTensorEquiv_tmul, map_one]
  have he : (1 : FiniteCompletion K w.1) ⊗ₜ[K] algebraMap K A k =
      algebraMap (FiniteCompletion K w.1) (FiniteCompletion K w.1 ⊗[K] A)
        (algebraMap K _ k) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp [Algebra.smul_def]
  rw [he, AlgEquiv.commutes]
  simp [Matrix.algebraMap_eq_diagonal]

private theorem chart_conj (c : UnramifiedChart τ r n) (hn : 0 < n)
    (w : FinitePlacesAbove K r) (k : K) :
    c.conj w (algebraMap K _ k) = algebraMap K _ (cmConjugation E K k) := by
  let i : Fin n := ⟨0, hn⟩
  have he := c.involution_eq (chartEquiv c.charts ((1 : R) ⊗ₜ[ℚ] algebraMap K A k)) w i i
  rw [← chartEquiv_localInvolution, KottwitzUnramified.localInvolution, AlgebraInvolution.baseChange_tmul,
    SecondKindInvolution.rationalInvolution_center, chart_center, chart_center,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at he
  exact he.symm

private def modelEquiv (φ : PlaceCharts K A r n) : R ⊗[ℚ] M ≃ₐ[R] R ⊗[ℚ] A where
  __ := (chartEquiv (matrixCharts K r n)).trans (chartEquiv φ).symm
  commutes' x := by
    apply (chartEquiv φ).injective
    change chartEquiv φ ((chartEquiv φ).symm (chartEquiv (matrixCharts K r n)
      (algebraMap R (R ⊗[ℚ] M) x))) = _
    rw [RingEquiv.apply_symm_apply]
    funext w
    rw [chartEquiv_algebraMap, chartEquiv_algebraMap]

private theorem model_apply (φ : PlaceCharts K A r n) (z : R ⊗[ℚ] M) :
    chartEquiv φ (modelEquiv φ z) = chartEquiv (matrixCharts K r n) z :=
  (chartEquiv φ).apply_symm_apply _

private theorem chart_model (φ : PlaceCharts K A r n) (X : M)
    (w : FinitePlacesAbove K r) (i j : Fin n) :
    chartEquiv φ (modelEquiv φ (1 ⊗ₜ[ℚ] X)) w i j = algebraMap K _ (X i j) := by
  rw [model_apply]
  change matrixCharts K r n w (placeTensorEquiv r M (1 ⊗ₜ[ℚ] X) w) i j = _
  rw [placeTensorEquiv_tmul, map_one]
  change Algebra.TensorProduct.rid K (FiniteCompletion K w.1) (FiniteCompletion K w.1)
    ((1 : FiniteCompletion K w.1) ⊗ₜ[K] X i j) = _
  simp [Algebra.smul_def]

/-- The trace representation transported to the given unramified matrix chart. -/
private def traceCenterMap (φ : PlaceCharts K A r n) (ρ : S →ₐ[K] M) :
    CenterMap r K S A where
  hom := (modelEquiv φ).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R R) (ρ.restrictScalars ℚ))
  center k := by
    apply (chartEquiv φ).injective
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, model_apply]
    funext w
    change chartEquiv (matrixCharts K r n) (1 ⊗ₜ[ℚ] ρ (algebraMap K S k)) w = _
    rw [ρ.commutes, chart_center, chart_center]

omit [Module.Finite K S] [Algebra E S] [IsScalarTower E K S] in
private theorem traceCenterMap_conj (c : UnramifiedChart τ r n) (hn : 0 < n)
    (ρ : S →ₐ[K] M) (hρ : ∀ s i j, ρ (IsCMField.complexConj S s) i j =
      cmConjugation E K (ρ s j.rev i.rev)) (s : S) :
    (traceCenterMap c.charts ρ).hom (1 ⊗ₜ[ℚ] IsCMField.complexConj S s) =
      τ.rationalInvolution.baseChange R ((traceCenterMap c.charts ρ).hom (1 ⊗ₜ[ℚ] s)) := by
  apply (chartEquiv c.charts).injective
  simp only [traceCenterMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [chartEquiv_localInvolution]
  funext w
  apply Matrix.ext
  intro i j
  rw [c.involution_eq, chart_model, chart_model, chart_conj c hn]
  exact congrArg (algebraMap K (FiniteCompletion K w.1)) (hρ s i j)

/-- At each place over an unramified chart, the CM conjugation is realized by
its antidiagonal involution. -/
def unramifiedEmbedding (T : CMFrobeniusField K n) (c : UnramifiedChart τ r n) (hn : 0 < n)
    (w : FinitePlacesAbove E r) :
    letI := T.realAlgebra E
    letI := T.realTower E
    CMPlaceEmbedding E K T.carrier A (FiniteCompletion E w.1)
      (frobeniusInvolution E K T.carrier) τ.involution := by
  letI := T.realAlgebra E
  letI := T.realTower E
  let ρ := (exists_trace E T.degree).choose
  have h := (exists_trace E T.degree).choose_spec
  apply cmPlaceEmbeddingOfCenterMap (traceCenterMap c.charts ρ) τ _
    (traceCenterMap_conj c hn ρ h.2) w
  exact (modelEquiv c.charts).injective.comp (TensorProduct.map_injective_of_flat_flat
    (LinearMap.id : R →ₗ[ℚ] R) (ρ.restrictScalars ℚ).toLinearMap Function.injective_id h.1)

end CMFrobeniusField
end Langlands.Shimura.PEL.KottwitzPointCount
