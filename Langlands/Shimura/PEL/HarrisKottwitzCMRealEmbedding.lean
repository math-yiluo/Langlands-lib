import Langlands.Shimura.PEL.HarrisKottwitzCMAwayEmbedding
import Langlands.Algebra.SeparableTensorProof
import Langlands.Shimura.Unitary.Domain

/-! # The real embeddings of the CM Frobenius field -/

noncomputable section
open NumberField Langlands.Algebra.SeparableTensor
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount.CMFrobeniusField

variable {E K S A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Field S] [NumberField S] [IsCMField S] [Algebra K S] [Module.Finite K S]
  [Algebra E S] [IsScalarTower E K S]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  {n : ℕ} {σ : SecondKindInvolution E K A} {Φ : (E →+* ℝ) → (K →+* ℂ)}

section Evaluation
variable [Algebra E ℝ] [Algebra E ℂ] [Algebra K ℂ] [IsScalarTower E K ℂ]
    [IsScalarTower E ℝ ℂ] (b : Fin n ≃ (S →ₐ[K] ℂ))

private def realEvaluation (E : Type) [Field E] [Algebra E K] [Algebra E S] [IsScalarTower E K S]
    [Algebra E ℝ] [Algebra E ℂ] [IsScalarTower E K ℂ] [IsScalarTower E ℝ ℂ] :
    ℝ ⊗[E] S →ₐ[ℝ] (Fin n → ℂ) :=
  AlgHom.pi fun i => Algebra.TensorProduct.lift (Algebra.ofId _ _)
    ((b i).restrictScalars E) (fun _ _ => Commute.all _ _)

omit [NumberField E] [IsTotallyReal E] [NumberField K] [IsTotallyComplex K]
  [Algebra.IsQuadraticExtension E K] [NumberField S] [IsCMField S] [Module.Finite K S] in
private theorem realEvaluation_tmul (t : ℝ) (s : S) (i : Fin n) :
    realEvaluation b E (t ⊗ₜ[E] s) i = (t : ℂ) * b i s := rfl

omit [NumberField E] [NumberField S] [IsCMField S] [Module.Finite K S] in
private theorem eval_preimage (x : ℂ ⊗[K] S) :
    ∃ y : ℝ ⊗[E] S, ∀ i, realEvaluation b E y i = embeddingEvaluation K S ℂ x (b i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨a + d, fun i => by rw [map_add, map_add, Pi.add_apply, Pi.add_apply, ha, hd]⟩
  | tmul z s =>
    let φ := algebraMap K ℂ
    obtain ⟨k, hk⟩ : ∃ k : K, cmConjugation E K k ≠ k := by
      by_contra! h
      exact cmConjugation_ne_one E K (AlgEquiv.ext h)
    have him : (φ k).im ≠ 0 := by
      intro h
      apply hk
      apply φ.injective
      rw [embedding_cmConjugation]
      apply Complex.ext <;> simp [h]
    let t := z.im / (φ k).im
    let r := z.re - t * (φ k).re
    have hz : (r : ℂ) + (t : ℂ) * φ k = z := by
      apply Complex.ext
      · simp [Complex.mul_re, r]
      · simp [Complex.mul_im, t, div_mul_cancel₀ _ him]
    refine ⟨r ⊗ₜ[E] s + t ⊗ₜ[E] (algebraMap K S k * s), fun i => ?_⟩
    rw [map_add, Pi.add_apply, realEvaluation_tmul, realEvaluation_tmul, map_mul,
      AlgHom.commutes, embeddingEvaluation_tmul, ← mul_assoc, ← add_mul, hz]

omit [NumberField S] [IsCMField S] in
private theorem realEvaluation_injective (h : Module.finrank K S = n) :
    Function.Injective (realEvaluation b E) := by
  let : FiniteDimensional E S := Module.Finite.trans K S
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (realEvaluation b E).toLinearMap) ?_).mpr
  · intro f
    obtain ⟨x, hx⟩ := (embeddingEvaluationStatement K S ℂ (fun _ => IsAlgClosed.splits _)).2
      (fun j => f (b.symm j))
    obtain ⟨y, hy⟩ := eval_preimage b (E := E) x
    exact ⟨y, funext fun i => (hy i).trans (by simp only [hx, b.symm_apply_apply])⟩
  · rw [Module.finrank_baseChange, ← Module.finrank_mul_finrank E K S,
      Algebra.IsQuadraticExtension.finrank_eq_two, h, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]

end Evaluation

/-- Use all extensions of the selected complex embedding as diagonal coordinates. -/
def realEmbedding (T : CMFrobeniusField K n) (C : HarrisSignatureCharts σ n Φ)
    (hΦ : IsCMSection E K Φ) (τ : E →+* ℝ) :
    letI := T.realAlgebra E
    letI := T.realTower E
    letI := τ.toAlgebra
    CMPlaceEmbedding E K T.carrier A ℝ (frobeniusInvolution E K T.carrier) σ.involution := by
  letI := T.realAlgebra E
  letI := T.realTower E
  letI := τ.toAlgebra
  letI := (Φ τ).toAlgebra
  letI := (Complex.ofRealHom.comp τ).toAlgebra
  letI : IsScalarTower E ℝ ℂ := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower E K ℂ := IsScalarTower.of_algebraMap_eq' (hΦ τ).symm
  let b : Fin n ≃ (T.carrier →ₐ[K] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card_of_splits K T.carrier ℂ (fun _ => IsAlgClosed.splits _),
      T.degree])
  let d : (Fin n → ℂ) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ := Matrix.diagonalAlgHom ℝ
  let e := C.equiv τ
  let g := realEvaluation b E
  let f := e.symm.toAlgHom.comp (d.comp g)
  have he (x : ℝ ⊗[E] T.carrier) : e (f x) = Matrix.diagonal (g x) := e.apply_symm_apply _
  have hd : Function.Injective d := fun _ _ h => Matrix.diagonal_injective h
  refine ⟨f, e.symm.injective.comp (hd.comp (realEvaluation_injective b T.degree)), ?_, ?_⟩
  · intro k
    apply e.injective
    rw [he, C.center]
    change Matrix.diagonal _ = Matrix.diagonal (fun _ => Φ τ k)
    congr 1
    funext i
    rw [show g = realEvaluation b E from rfl, realEvaluation_tmul, AlgHom.commutes,
      Complex.ofReal_one, one_mul]
    rfl
  · apply intertwine_of_one_tmul
    intro s
    apply e.injective
    rw [he, C.compatible, he, signatureAdjoint_diagonal]
    congr 1
    funext i
    change realEvaluation b E (1 ⊗ₜ[E] IsCMField.complexConj T.carrier s) i =
      star (realEvaluation b E (1 ⊗ₜ[E] s) i)
    rw [realEvaluation_tmul, realEvaluation_tmul, Complex.ofReal_one, one_mul, one_mul]
    exact IsCMField.complexEmbedding_complexConj T.carrier (b i).toRingHom s

section Transport
variable {R R' : Type} [Field R] [Field R'] [Algebra E R] [Algebra E R']
    {c : AlgebraInvolution E S} {τ : AlgebraInvolution E A}

private def transport (f : CMPlaceEmbedding E K S A R c τ) (u : R ≃ₐ[E] R') :
    CMPlaceEmbedding E K S A R' c τ := by
  let g := Algebra.TensorProduct.congr u.symm (AlgEquiv.refl : S ≃ₐ[E] S)
  let h := Algebra.TensorProduct.congr u (AlgEquiv.refl : A ≃ₐ[E] A)
  let l : R' ⊗[E] S →ₐ[R'] R' ⊗[E] A := {
    toRingHom := h.toRingHom.comp (f.hom.toRingHom.comp g.toRingHom)
    commutes' := fun x => by
      change h (f.hom (g (algebraMap R' (R' ⊗[E] S) x))) = _
      have hg : g (algebraMap R' (R' ⊗[E] S) x) = algebraMap R _ (u.symm x) := by
        simp [g, Algebra.TensorProduct.algebraMap_apply]
      rw [hg, AlgHom.commutes]
      simp [h, Algebra.TensorProduct.algebraMap_apply] }
  have he (s : S) : l (1 ⊗ₜ[E] s) = h (f.hom (1 ⊗ₜ[E] s)) := by
    change h (f.hom (g (1 ⊗ₜ[E] s))) = _
    simp [g]
  refine ⟨l, h.injective.comp (f.injective.comp g.injective), ?_, ?_⟩
  · intro k
    rw [he, f.center]
    simp [h]
  · apply intertwine_of_one_tmul
    intro s
    have hs := f.involution (1 ⊗ₜ[E] s)
    rw [AlgebraInvolution.baseChange_tmul] at hs
    rw [he, he, hs]
    exact τ.changeCoefficients_involution u.toAlgHom _

end Transport

/-- The diagonal embedding transported to the completion at a real place. -/
def infiniteEmbedding (T : CMFrobeniusField K n) (C : HarrisSignatureCharts σ n Φ)
    (hΦ : IsCMSection E K Φ) (w : InfinitePlace E) :
    letI := T.realAlgebra E
    letI := T.realTower E
    CMPlaceEmbedding E K T.carrier A w.Completion (frobeniusInvolution E K T.carrier)
      σ.involution := by
  letI := T.realAlgebra E
  letI := T.realTower E
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)
  let τ : E →+* ℝ := e.toRingHom.comp (algebraMap E w.Completion)
  letI := τ.toAlgebra
  let u : ℝ ≃ₐ[E] w.Completion := { e.symm with commutes' := fun _ => e.symm_apply_apply _ }
  exact transport (T.realEmbedding C hΦ τ) u

end Langlands.Shimura.PEL.KottwitzPointCount.CMFrobeniusField
