import Langlands.HarmonicAnalysis.UnitConjugation.SplitAdjointDiscriminant
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Finite descent of a product of full matrix charts -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Algebra.TensorProduct Matrix Module
open scoped TensorProduct

universe u v w j

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  {E : Type w} [Field E] [Algebra F E]
  {ι : Type j} {d : ι → ℕ}

private def scalarMatrixRepresentation
    (e : E ⊗[F] A ≃ₐ[E] SplitMatrixProduct E d) : A →ₐ[F] SplitMatrixProduct E d :=
  (e.toAlgHom.restrictScalars F).comp includeRight

private def restrictMatrixProductEntries [Fintype ι] (f : A →ₐ[F] SplitMatrixProduct E d)
    (L : IntermediateField F E) (hf : ∀ a i j k, f a i j k ∈ L) :
    A →ₐ[F] SplitMatrixProduct L d :=
  AlgHom.pi fun i => {
    toFun a j k := ⟨f a i j k, hf a i j k⟩
    map_zero' := by
      ext j k
      exact congrArg (fun N : SplitMatrixProduct E d => N i j k) f.map_zero
    map_one' := by
      ext j k
      simp [Matrix.one_apply, apply_ite]
    map_add' a b := by
      ext j k
      exact congrArg (fun N : SplitMatrixProduct E d => N i j k) (f.map_add a b)
    map_mul' a b := by
      ext j k
      change f (a * b) i j k =
        ((∑ l, (⟨f a i j l, hf a i j l⟩ : L) * ⟨f b i l k, hf b i l k⟩ : L) : E)
      simp [Matrix.mul_apply]
    commutes' r := by
      ext j k
      by_cases h : j = k <;> simp [Algebra.algebraMap_eq_smul_one, h] }

variable [Fintype ι]

private def restrictedSplitProductHom (e : E ⊗[F] A ≃ₐ[E] SplitMatrixProduct E d)
    (L : IntermediateField F E) (hf : ∀ a i j k, scalarMatrixRepresentation e a i j k ∈ L) :
    L ⊗[F] A →ₐ[L] SplitMatrixProduct L d :=
  AlgHom.liftEquiv F L A _ (restrictMatrixProductEntries (scalarMatrixRepresentation e) L hf)

private theorem restrictedSplitProductHom_coe (e : E ⊗[F] A ≃ₐ[E] SplitMatrixProduct E d)
    (L : IntermediateField F E) (hf : ∀ a i j k, scalarMatrixRepresentation e a i j k ∈ L)
    (x : L ⊗[F] A) (i : ι) (j k : Fin (d i)) :
    ((restrictedSplitProductHom e L hf x i j k : L) : E) =
      e (TensorProduct.map L.val.toLinearMap (LinearMap.id : A →ₗ[F] A) x) i j k := by
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    simp only [restrictedSplitProductHom, AlgHom.liftEquiv_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply]
    change (l : E) * e ((1 : E) ⊗ₜ[F] a) i j k = e ((l : E) ⊗ₜ[F] a) i j k
    have h : (l : E) ⊗ₜ[F] a = (l : E) • ((1 : E) ⊗ₜ[F] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul]
    rfl
  | add x y hx hy =>
    simpa only [map_add, Pi.add_apply, Matrix.add_apply, IntermediateField.coe_add] using
      congrArg₂ (· + ·) hx hy

/-- A split product chart over a Galois extension is defined over a finite
Galois intermediate field, with the same matrix coordinates on the base algebra. -/
def FiniteGaloisSplitProductDescentStatement (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] (E : Type w) [Field E] [Algebra F E] [IsGalois F E]
    (ι : Type j) [Fintype ι] (d : ι → ℕ) : Prop :=
  ∀ e : E ⊗[F] A ≃ₐ[E] SplitMatrixProduct E d,
    ∃ L : FiniteGaloisIntermediateField F E,
    ∃ f : L.toIntermediateField ⊗[F] A ≃ₐ[L.toIntermediateField]
      SplitMatrixProduct L.toIntermediateField d,
      ∀ a i j k, (f ((1 : L.toIntermediateField) ⊗ₜ[F] a) i j k : E) =
        e ((1 : E) ⊗ₜ[F] a) i j k

/-- A split product chart over a Galois extension is defined over a finite
Galois intermediate field, with the same matrix coordinates on the base algebra. -/
def FiniteSplitProductDescentStatement (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A]
    (E : Type w) [Field E] [Algebra F E] (ι : Type j) (d : ι → ℕ) [Fintype ι]
    [FiniteDimensional F A] [IsGalois F E] : Prop :=
  ∀ e : E ⊗[F] A ≃ₐ[E] SplitMatrixProduct E d,
    ∃ L : FiniteGaloisIntermediateField F E,
    ∃ f : L.toIntermediateField ⊗[F] A ≃ₐ[L.toIntermediateField]
      SplitMatrixProduct L.toIntermediateField d,
      ∀ a i j k, (f ((1 : L.toIntermediateField) ⊗ₜ[F] a) i j k : E) =
        e ((1 : E) ⊗ₜ[F] a) i j k

theorem finiteSplitProductDescent [FiniteDimensional F A] [IsGalois F E] :
    FiniteSplitProductDescentStatement F A E ι d := by
  classical
  intro e
  let b := Module.finBasis F A
  let J := Fin (Module.finrank F A) × SplitMatrixEntry d
  let S : Set E := Set.range fun p : J => scalarMatrixRepresentation e (b p.1) p.2.1 p.2.2.1 p.2.2.2
  have : Finite S := by dsimp [S]; infer_instance
  let L₀ := FiniteGaloisIntermediateField.adjoin F S
  let L := L₀.toIntermediateField
  have hL (a : A) (i : ι) (j k : Fin (d i)) : scalarMatrixRepresentation e a i j k ∈ L := by
    have h : scalarMatrixRepresentation e a i j k =
        ∑ t, b.repr a t • scalarMatrixRepresentation e (b t) i j k := by
      conv_lhs => rw [← b.sum_repr a]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
    rw [h]
    apply IntermediateField.sum_mem
    intro t _
    apply IntermediateField.smul_mem
    exact FiniteGaloisIntermediateField.subset_adjoin F S ⟨⟨t, i, j, k⟩, rfl⟩
  let f := restrictedSplitProductHom e L hL
  have hInj : Function.Injective f := by
    have ht := TensorProduct.map_injective_of_flat_flat L.val.toLinearMap
      (LinearMap.id : A →ₗ[F] A) Subtype.val_injective Function.injective_id
    intro x y h
    apply ht
    apply e.injective
    funext i j k
    rw [← restrictedSplitProductHom_coe e L hL x i j k,
      ← restrictedSplitProductHom_coe e L hL y i j k]
    exact congrArg (fun N : SplitMatrixProduct L d => (N i j k : E)) h
  have hDim : Module.finrank L (L ⊗[F] A) = Module.finrank L (SplitMatrixProduct L d) := by
    have h := e.toLinearEquiv.finrank_eq
    simpa only [Module.finrank_baseChange, Module.finrank_pi_fintype, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one] using h
  have hSurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  refine ⟨L₀, AlgEquiv.ofBijective f ⟨hInj, hSurj⟩, fun a i j k => ?_⟩
  change (restrictedSplitProductHom e L hL (1 ⊗ₜ[F] a) i j k : E) = e (1 ⊗ₜ[F] a) i j k
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one]
    using restrictedSplitProductHom_coe e L hL (1 ⊗ₜ[F] a) i j k

end Langlands.HarmonicAnalysis.UnitConjugation
