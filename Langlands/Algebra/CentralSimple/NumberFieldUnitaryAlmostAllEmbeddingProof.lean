import Langlands.Algebra.CentralSimple.NumberFieldUnitaryAlmostAllEmbeddingStatement
import Langlands.Algebra.CentralSimple.UnitaryGoodPlaces
import Langlands.Shimura.Unitary.ComplexMatrixSplitting

/-! # Local embeddings of fields with involution at almost all places -/

noncomputable section

open scoped TensorProduct
open Filter Matrix Module NumberField
open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.Shimura Langlands.Shimura.FiniteUnitary

namespace Langlands.CentralSimple

open UnitaryLocalQuadratic UnitaryLocalWitt UnitarySplitPlace UnitaryNonsplitPlace

private theorem exists_completed_traceForm.{v} {F E P K : Type v}
    [Field F] [CharZero F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E] [FiniteDimensional F E] [Field P] [Algebra E P] [Algebra F P]
    [IsScalarTower F E P] [FiniteDimensional E P] [Field K] [Algebra F K]
    (σ : FirstKindInvolution F P)
    (hσ : ∀ e : E, σ (algebraMap E P e) = algebraMap E P (conjugation F E e)) :
    let d := finrank E P
    let M := Matrix (Fin d) (Fin d) (K ⊗[F] E)
    let θ := matrixTranspose (localConj F E K) d
    ∃ (G : Mˣ) (hG : θ (G : M) = G) (ρ : K ⊗[F] P →ₐ[K] M),
      Function.Injective ρ ∧
      (∀ e : E, ρ (1 ⊗ₜ[F] algebraMap E P e) = algebraMap (K ⊗[F] E) M (1 ⊗ₜ[F] e)) ∧
      (∀ x, ρ (σ.baseChange K x) = θ.adjoint G hG (ρ x)) ∧
      (-1) ^ (d / 2) * (G : M).det = 1 := by
  classical
  dsimp only
  let d := finrank E P
  let M₀ := Matrix (Fin d) (Fin d) E
  let M := Matrix (Fin d) (Fin d) (K ⊗[F] E)
  let θ₀ := matrixTranspose (UnitaryLocalQuadratic.conj F E) d
  let θ := matrixTranspose (localConj F E K) d
  obtain ⟨H, hH, ρ₀, hinj₀, hρ₀, hdet⟩ := UnitaryTraceForm.exists_traceForm
    (conjugation F E) σ hσ (conjugation_involutive F E) (conjugation_ne_one F E)
  change θ₀ (H : M₀) = H at hH
  change ∀ x, ρ₀ (σ x) = θ₀.adjoint H hH (ρ₀ x) at hρ₀
  let ι : E →ₐ[F] K ⊗[F] E := Algebra.TensorProduct.includeRight
  let μ : M₀ →ₐ[F] M := ι.mapMatrix
  let G := Units.map μ.toMonoidHom H
  have hμθ (X : M₀) : θ (μ X) = μ (θ₀ X) := by
    apply Matrix.ext
    intro i j
    exact localConj_tmul F E K 1 (X j i)
  have hG : θ (G : M) = G := (hμθ (H : M₀)).trans (congrArg μ hH)
  have hμadj (X : M₀) :
      μ (θ₀.adjoint H hH X) = θ.adjoint G hG (μ X) := by
    rw [AlgebraInvolution.adjoint_apply, AlgebraInvolution.adjoint_apply, map_mul, map_mul, hμθ]
    rfl
  let f := Algebra.TensorProduct.map (AlgHom.id K K) (ρ₀.restrictScalars F)
  let ρ := (ComplexMatrix.tensorAlgEquiv F K E d).toAlgHom.comp f
  have hinjf : Function.Injective f :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id : K →ₗ[F] K)
      (ρ₀.restrictScalars F).toLinearMap Function.injective_id hinj₀
  have hρ_tmul (k : K) (x : P) : ρ (k ⊗ₜ[F] x) = k • μ (ρ₀ x) := by
    apply Matrix.ext
    intro i j
    change (k ⊗ₜ[F] ρ₀ x i j) = k • ((1 : K) ⊗ₜ[F] ρ₀ x i j)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨G, hG, ρ, (ComplexMatrix.tensorAlgEquiv F K E d).injective.comp hinjf, ?_, ?_, ?_⟩
  · intro e
    rw [hρ_tmul, one_smul, AlgHom.commutes]
    apply Matrix.ext
    intro i j
    change ι ((algebraMap E M₀ e) i j) = (algebraMap (K ⊗[F] E) M (ι e)) i j
    rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    by_cases h : i = j <;> simp [h]
  · intro x
    induction x using TensorProduct.inductionOn with
    | tmul k x =>
      rw [FirstKindInvolution.baseChange_tmul, hρ_tmul, hρ_tmul,
        AlgebraInvolution.apply_smul, hρ₀, hμadj]
    | add x y hx hy =>
      rw [FirstKindInvolution.map_add, map_add, hx, hy, map_add, AlgebraInvolution.apply_add]
  · change (-1) ^ (d / 2) * (ι.toRingHom.mapMatrix (H : M₀)).det = 1
    rw [← ι.toRingHom.map_det, hdet, det_maxWittGram, map_pow, map_neg, map_one,
      ← mul_pow, neg_mul_neg, one_mul, one_pow]

set_option maxHeartbeats 800000 in
/-- The almost-all-places embedding theorem for a unitary central simple algebra. -/
theorem numberFieldUnitaryAlmostAllEmbedding.{u} :
    NumberFieldUnitaryAlmostAllEmbeddingStatement.{u} := by
  classical
  intro F E B _ _ _ _ _ _ _ _ _ _ _ _ _ τ hτ
  have : FiniteDimensional F E :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  let : NumberField E := NumberField.of_module_finite F E
  let good (w : Global.FinitePlace F) :=
    ∀ (h : ¬ IsSquare (algebraMap F (w.adicCompletion F) (skewSq F E)))
      (q : Global.AdelicFunctoriality.FinitePlacesAbove E w) (d : ℕ),
      0 < d → Even d → ChartNormCondition w h q τ d
  have hgood : ∀ᶠ w in cofinite, good w := eventually_chartNormCondition τ hτ
  have hbad : {w : Global.FinitePlace F | ¬ good w}.Finite := eventually_cofinite.1 hgood
  let bad := splitBadPlaces F E B ∪ hbad.toFinset
  refine ⟨Finset.univ.map Function.Embedding.inl ∪ bad.map Function.Embedding.inr, ?_⟩
  intro v hv
  cases v with
  | inl v =>
    exact (hv (Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, Finset.mem_univ v, rfl⟩))).elim
  | inr w =>
    have hw : w ∉ bad := fun h => hv (Finset.mem_union_right _
      (Finset.mem_map.2 ⟨w, h, rfl⟩))
    have hws : w ∉ splitBadPlaces F E B := fun h => hw (Finset.mem_union_left _ h)
    have hwg : good w := by
      by_contra hn
      exact hw (Finset.mem_union_right _ (hbad.mem_toFinset.2 hn))
    intro P _ _ _ _ _ σ hσ hdim
    let K := w.adicCompletion F
    let d := finrank E P
    let M := Matrix (Fin d) (Fin d) (K ⊗[F] E)
    let θ := matrixTranspose (localConj F E K) d
    obtain ⟨G, hG, ρ, hρ, hρE, hρσ, hdet⟩ := exists_completed_traceForm (K := K) σ hσ
    have hchart :
        ∃ Ψ : M ≃ₐ[K] K ⊗[F] B, (∀ X, Ψ (θ.adjoint G hG X) = τ.baseChange K (Ψ X)) ∧
          ∀ z : K ⊗[F] E, Ψ (algebraMap _ M z) = centerMap w z := by
      by_cases hs : IsSquare (algebraMap F K (skewSq F E))
      · obtain ⟨r, hr⟩ := hs
        exact exists_splitChart w (r := r) (by simpa only [pow_two] using hr.symm)
          τ hτ hws d hdim G hG
      · let q := Global.AdelicFunctoriality.placeAbove E w
        have hnorm : Odd d ∨ ChartNormCondition w hs q τ d := by
          rcases Nat.even_or_odd d with he | ho
          · exact Or.inr (hwg hs q d Module.finrank_pos he)
          · exact Or.inl ho
        exact exists_nonsplitChart w hs q τ hτ d hdim hnorm G hG
          (Or.inr ⟨1, by rw [hdet, AlgebraInvolution.apply_one, one_mul]⟩)
    obtain ⟨Ψ, hΨτ, hΨE⟩ := hchart
    let φ : K ⊗[F] P →ₐ[K] K ⊗[F] B := Ψ.toAlgHom.comp ρ
    refine ⟨φ, Ψ.injective.comp hρ, ?_, ?_⟩
    · intro e
      change Ψ (ρ (1 ⊗ₜ[F] algebraMap E P e)) = 1 ⊗ₜ[F] algebraMap E B e
      rw [hρE, hΨE, centerMap_tmul]
    · intro y
      change K ⊗[F] P at y
      exact (congrArg Ψ (hρσ y)).trans (hΨτ (ρ y))

end Langlands.CentralSimple
