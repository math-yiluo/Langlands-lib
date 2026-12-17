import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Tensor products with a finite separable extension over an algebraically closed field -/

noncomputable section

open scoped TensorProduct

namespace Langlands.FieldTheory.EmbeddingTensor

variable (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- The map `L ⊗[k] K → ∏_{σ : K →ₐ[k] L} L`, `a ⊗ x ↦ (a σ(x))_σ`. -/
def embeddingTensorHom : L ⊗[k] K →ₐ[L] ((K →ₐ[k] L) → L) :=
  AlgHom.pi fun σ => Algebra.TensorProduct.lift (AlgHom.id L L) σ (fun _ _ => Commute.all _ _)

@[simp]
theorem embeddingTensorHom_tmul (a : L) (x : K) (σ : K →ₐ[k] L) :
    embeddingTensorHom k K L (a ⊗ₜ[k] x) σ = a * σ x := rfl

/-- The tuples `(σ(x))_σ` span the finite product, by linear independence of characters. -/
theorem embeddingTensorHom_surjective [FiniteDimensional k K] :
    Function.Surjective (embeddingTensorHom k K L) := by
  have hli : LinearIndependent L (fun σ : K →ₐ[k] L => (σ : K → L)) :=
    (linearIndependent_monoidHom K L).comp
      (fun σ : K →ₐ[k] L => σ.toRingHom.toMonoidHom)
      (fun σ τ h => AlgHom.ext fun b => congrArg (fun f : K →* L => f b) h)
  have hs : Submodule.span L (Set.range (fun x : K => fun σ : K →ₐ[k] L => σ x)) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr hli
  change Function.Surjective (embeddingTensorHom k K L).toLinearMap
  apply LinearMap.range_eq_top.mp
  apply top_le_iff.mp
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact ⟨1 ⊗ₜ[k] x, by ext σ; simp⟩

/-- For `K/k` finite separable and `L` algebraically closed, `L ⊗[k] K` is the product of copies
of `L` indexed by the `k`-embeddings of `K` into `L`. -/
theorem embeddingTensorHom_bijective [FiniteDimensional k K] [Algebra.IsSeparable k K]
    [IsAlgClosed L] : Function.Bijective (embeddingTensorHom k K L) := by
  have hd : Module.finrank L (L ⊗[k] K) = Module.finrank L ((K →ₐ[k] L) → L) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, AlgHom.card]
  have hs := embeddingTensorHom_surjective k K L
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (embeddingTensorHom k K L).toLinearMap)).mpr hs, hs⟩

variable {k K L} (A : Type*) [CommRing A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]

/-- The map `K ⊗[k] A → A`, `x ⊗ a ↦ σ(x) a`, for an `L`-algebra `A` and `σ : K →ₐ[k] L`. -/
def evalTensor (σ : K →ₐ[k] L) : K ⊗[k] A →ₐ[k] A :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k L A).comp σ) (AlgHom.id k A)
    (fun _ _ => Commute.all _ _)

@[simp]
theorem evalTensor_tmul (σ : K →ₐ[k] L) (x : K) (a : A) :
    evalTensor A σ (x ⊗ₜ[k] a) = algebraMap L A (σ x) * a := rfl

/-- For `K/k` finite separable, `L` algebraically closed and `A` an `L`-algebra, the maps
`x ⊗ a ↦ σ(x) a` identify `K ⊗[k] A` with the product of copies of `A` indexed by the
`k`-embeddings `σ : K → L`. -/
theorem evalTensor_pi_bijective [FiniteDimensional k K] [Algebra.IsSeparable k K]
    [IsAlgClosed L] :
    Function.Bijective fun (t : K ⊗[k] A) (σ : K →ₐ[k] L) => evalTensor A σ t := by
  classical
  let Φ := AlgEquiv.ofBijective (embeddingTensorHom k K L) (embeddingTensorHom_bijective k K L)
  let E : K ⊗[k] A ≃+* ((K →ₐ[k] L) → A) :=
    (Algebra.TensorProduct.comm k K A).toRingEquiv.trans <|
      (Algebra.TensorProduct.cancelBaseChange k L L A K).symm.toRingEquiv.trans <|
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := A)) Φ).toRingEquiv.trans
          (Algebra.TensorProduct.piScalarRight L L A (K →ₐ[k] L)).toRingEquiv
  have hE : ∀ t : K ⊗[k] A, (fun σ : K →ₐ[k] L => evalTensor A σ t) = E t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x a =>
      funext σ
      simp [E, Φ, Algebra.smul_def]
    | add s t hs ht =>
      rw [map_add, ← hs, ← ht]
      funext σ
      simp
  have hf : (fun (t : K ⊗[k] A) (σ : K →ₐ[k] L) => evalTensor A σ t) = E := funext hE
  rw [hf]
  exact E.bijective

end Langlands.FieldTheory.EmbeddingTensor
