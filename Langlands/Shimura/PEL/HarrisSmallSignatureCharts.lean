import Langlands.Algebra.BrauerSemilinear
import Langlands.Shimura.PEL.HarrisSmallUnitaryData
import Langlands.Shimura.Unitary.HarrisLevels

/-! # Harris signature charts on a small presentation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField _root_.Algebra
open scoped TensorProduct

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)

/-- Relabel the real embeddings by precomposing with the inverse field isomorphism. -/
def realEmbeddingEquiv : (S.realField →+* ℝ) ≃ (E →+* ℝ) where
  toFun τ := τ.comp S.realEquiv.symm.toRingHom
  invFun τ := τ.comp S.realEquiv.toRingHom
  left_inv τ := RingHom.ext fun x => congrArg τ (S.realEquiv.symm_apply_apply x)
  right_inv τ := RingHom.ext fun x => congrArg τ (S.realEquiv.apply_symm_apply x)

@[simp]
theorem realEmbeddingEquiv_apply_realEquiv (τ : S.realField →+* ℝ) (x : S.realField) :
    S.realEmbeddingEquiv τ (S.realEquiv x) = τ x :=
  congrArg τ (S.realEquiv.symm_apply_apply x)

/-- Carry the prescribed complex embedding above each real embedding to the small fields. -/
def cmSection (Φ : (E →+* ℝ) → (F →+* ℂ)) (τ : S.realField →+* ℝ) : S.cmField →+* ℂ :=
  (Φ (S.realEmbeddingEquiv τ)).comp S.cmEquiv.toRingHom

theorem isCMSection_cmSection {Φ : (E →+* ℝ) → (F →+* ℂ)} (hΦ : IsCMSection E F Φ) :
    IsCMSection S.realField S.cmField (S.cmSection Φ) := by
  intro τ
  ext x
  change Φ (S.realEmbeddingEquiv τ) (S.cmEquiv (algebraMap S.realField S.cmField x)) = _
  rw [S.map_realCM]
  exact (RingHom.congr_fun (hΦ (S.realEmbeddingEquiv τ)) (S.realEquiv x)).trans
    (congrArg Complex.ofReal (S.realEmbeddingEquiv_apply_realEquiv τ x))

/-- Identify the real scalar extensions at corresponding embeddings of the real fields. -/
def realTensorEquiv (τ : S.realField →+* ℝ) :
    letI : Algebra S.realField ℝ := τ.toAlgebra
    letI : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
    (ℝ ⊗[S.realField] S.algebra) ≃ₐ[ℝ] (ℝ ⊗[E] A) := by
  letI : Algebra S.realField ℝ := τ.toAlgebra
  letI : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
  let e := Langlands.Brauer.tensorSemilinearEquiv S.realEquiv.toRingEquiv
    (RingEquiv.refl ℝ) S.algebraEquiv.toRingEquiv
    (fun x => (S.realEmbeddingEquiv_apply_realEquiv τ x).symm) S.map_realAlgebra
  refine AlgEquiv.ofRingEquiv (f := e) fun x => ?_
  change x ⊗ₜ[E] S.algebraEquiv 1 = x ⊗ₜ[E] (1 : A)
  rw [map_one]

@[simp]
theorem realTensorEquiv_tmul (τ : S.realField →+* ℝ) (x : ℝ) (a : S.algebra) :
    letI : Algebra S.realField ℝ := τ.toAlgebra
    letI : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
    S.realTensorEquiv τ (x ⊗ₜ a) = x ⊗ₜ S.algebraEquiv a := rfl

theorem realTensorEquiv_involution (τ : S.realField →+* ℝ) :
    letI : Algebra S.realField ℝ := τ.toAlgebra
    letI : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
    ∀ x, S.realTensorEquiv τ (S.datum.involution.baseChange ℝ x) =
      D.involution.baseChange ℝ (S.realTensorEquiv τ x) := by
  let : Algebra S.realField ℝ := τ.toAlgebra
  let : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
  change ∀ x : ℝ ⊗[S.realField] S.algebra, _
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul x a =>
    simp only [AlgebraInvolution.baseChange_tmul, realTensorEquiv_tmul, S.map_involution]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option maxHeartbeats 600000 in
/-- Use the given matrices at the corresponding places of the small datum. -/
def charts : HarrisSignatureCharts S.datum.toSecondKindInvolution n (S.cmSection Φ) where
  rank_gt_one := C.rank_gt_one
  distinguished := S.realEmbeddingEquiv.symm C.distinguished
  equiv τ := (S.realTensorEquiv τ).trans (C.equiv (S.realEmbeddingEquiv τ))
  compatible τ := by
    classical
    let : Algebra S.realField ℝ := τ.toAlgebra
    let : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
    change ∀ x : ℝ ⊗[S.realField] S.algebra, _
    intro x
    change C.equiv _ (S.realTensorEquiv τ (S.datum.involution.baseChange ℝ x)) = _
    rw [S.realTensorEquiv_involution τ, C.compatible]
    have hτ : (S.realEmbeddingEquiv τ = C.distinguished) ↔
        τ = S.realEmbeddingEquiv.symm C.distinguished := (S.realEmbeddingEquiv.eq_symm_apply).symm
    rw [if_congr hτ rfl rfl]
    rfl
  center τ k := by
    let : Algebra S.realField ℝ := τ.toAlgebra
    let : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
    change C.equiv _ (S.realTensorEquiv τ ((1 : ℝ) ⊗ₜ algebraMap S.cmField S.algebra k)) = _
    rw [S.realTensorEquiv_tmul, S.map_cmAlgebra]
    exact C.center (S.realEmbeddingEquiv τ) (S.cmEquiv k)

@[simp]
theorem realEmbeddingEquiv_charts_distinguished :
    S.realEmbeddingEquiv (S.charts C).distinguished = C.distinguished :=
  S.realEmbeddingEquiv.apply_symm_apply _

theorem charts_component (τ : S.realField →+* ℝ) (a : S.algebra) :
    (S.charts C).component τ a = C.component (S.realEmbeddingEquiv τ) (S.algebraEquiv a) := by
  let : Algebra S.realField ℝ := τ.toAlgebra
  let : Algebra E ℝ := (S.realEmbeddingEquiv τ).toAlgebra
  change C.equiv _ (S.realTensorEquiv τ ((1 : ℝ) ⊗ₜ a)) = _
  rw [S.realTensorEquiv_tmul]
  rfl

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
