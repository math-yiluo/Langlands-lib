import Langlands.Algebra.CentralSimple.SeparableClosureChart
import Langlands.Algebra.CentralSimple.SplitMaximalEtaleEmbedding
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Etale.Field

/-! # Geometric conjugacy and self-centralization of maximal étale embeddings -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.CentralSimple

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Etale k A]
  [FiniteDimensional k A] [Ring B] [Algebra k B] [FiniteDimensional k B]
  [Algebra.IsCentral k B] [IsSimpleRing B]

/-- Two maximal étale embeddings are conjugate over a separably closed extension.
The extended image of the first embedding is its own centralizer there. -/
theorem maximalEtaleEmbedding_geometricComparison
    (L : Type u) [Field L] [Algebra k L] [IsSepClosed L]
    (hdim : Module.finrank k B = Module.finrank k A ^ 2)
    (f g : A →ₐ[k] B) (hf : Function.Injective f) (hg : Function.Injective g) :
    let fL := Algebra.TensorProduct.map (AlgHom.id L L) f
    let gL := Algebra.TensorProduct.map (AlgHom.id L L) g
    (∃ u : (L ⊗[k] B)ˣ, ∀ y, gL y = u * fL y * ↑u⁻¹) ∧
      ∀ x, (∀ y, x * fL y = fL y * x) → ∃ y, fL y = x := by
  classical
  dsimp only
  let fL := Algebra.TensorProduct.map (AlgHom.id L L) f
  let gL := Algebra.TensorProduct.map (AlgHom.id L L) g
  let : IsArtinianRing (L ⊗[k] A) := isArtinian_of_tower L inferInstance
  let I := PrimeSpectrum (L ⊗[k] A)
  let : Fintype I := Fintype.ofFinite I
  let a : L ⊗[k] A ≃ₐ[L] (I → L) := Algebra.FormallyEtale.equivPiOfIsSepClosed L _
  let n := reducedDegree k B
  let b := (sepClosedExtensionChart k B L).trans (algEquivMatrix' (n := Fin n) (R := L)).symm
  have hI : Fintype.card I = Module.finrank L (Fin n → L) := by
    have hCard := a.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card] at hCard
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hCard]
    apply Nat.pow_left_injective two_ne_zero
    change Module.finrank k A ^ 2 = n ^ 2
    rw [← hdim, pow_two]
    exact finrank_eq_reducedDegree_mul_self k B
  let f' := b.toAlgHom.comp (fL.comp a.symm.toAlgHom)
  let g' := b.toAlgHom.comp (gL.comp a.symm.toAlgHom)
  have hfL : Function.Injective fL := Module.Flat.lTensor_preserves_injective_linearMap _ hf
  have hgL : Function.Injective gL := Module.Flat.lTensor_preserves_injective_linearMap _ hg
  obtain ⟨⟨w, hw⟩, hc⟩ := splitMaximalEtaleEmbedding_conjugacy_and_selfCentralizer hI f' g'
    (b.injective.comp (hfL.comp a.symm.injective)) (b.injective.comp (hgL.comp a.symm.injective))
  let u := Units.map b.symm.toMonoidHom w
  refine ⟨⟨u, fun y => b.injective ?_⟩, ?_⟩
  · change b (gL y) = b ((u : L ⊗[k] B) * fL y * ↑u⁻¹)
    rw [map_mul, map_mul]
    change b (gL y) = b (b.symm ↑w) * b (fL y) * b (b.symm ↑w⁻¹)
    rw [b.apply_symm_apply, b.apply_symm_apply]
    simpa only [f', g', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, a.symm_apply_apply] using hw (a y)
  · intro x hx
    obtain ⟨y, hy⟩ := hc (b x) (fun z => by
      change b x * b (fL (a.symm z)) = b (fL (a.symm z)) * b x
      rw [← map_mul, hx (a.symm z), map_mul])
    exact ⟨a.symm y, b.injective hy⟩

omit [Algebra.Etale k A] [FiniteDimensional k A] [FiniteDimensional k B]
    [Algebra.IsCentral k B] [IsSimpleRing B] in
private theorem mem_range_of_baseChange_one_tmul
    {L : Type u} [Field L] [Algebra k L] (f : A →ₐ[k] B) (x : B)
    (h : ∃ y : L ⊗[k] A,
      Algebra.TensorProduct.map (AlgHom.id L L) f y = (1 : L) ⊗ₜ[k] x) :
    ∃ y : A, f y = x := by
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : L) ≠ 0)
  let eval (C : Type u) [AddCommGroup C] [Module k C] : L ⊗[k] C →ₗ[k] C :=
    (TensorProduct.lid k C).toLinearMap.comp (TensorProduct.map p LinearMap.id)
  have ht (C : Type u) [AddCommGroup C] [Module k C] (l : L) (a : C) :
      eval C (l ⊗ₜ[k] a) = p l • a := rfl
  have he (y : L ⊗[k] A) :
      eval B (Algebra.TensorProduct.map (AlgHom.id L L) f y) = f (eval A y) := by
    induction y using TensorProduct.inductionOn with
    | tmul l a => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ht, ht, map_smul]
    | add y z hy hz => simp only [map_add, hy, hz]
  obtain ⟨y, hy⟩ := h
  have hz := he y
  rw [hy, ht, hp, one_smul] at hz
  exact ⟨eval A y, hz.symm⟩

/-- The image of a maximal étale embedding of the specified dimension
is its own centralizer over the original field. -/
theorem maximalEtaleEmbedding_selfCentralizer
    (hdim : Module.finrank k B = Module.finrank k A ^ 2)
    (f : A →ₐ[k] B) (hf : Function.Injective f) (x : B)
    (hx : ∀ a : A, x * f a = f a * x) : ∃ a, f a = x := by
  let L := SeparableClosure k
  let fL := Algebra.TensorProduct.map (AlgHom.id L L) f
  have hL (a : L ⊗[k] A) : (1 : L) ⊗ₜ[k] x * fL a = fL a * ((1 : L) ⊗ₜ[k] x) := by
    induction a using TensorProduct.inductionOn with
    | tmul l a => simp [fL, Algebra.TensorProduct.tmul_mul_tmul, hx a]
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  exact mem_range_of_baseChange_one_tmul f x
    ((maximalEtaleEmbedding_geometricComparison L hdim f f hf hf).2 _ hL)

/-- Maximal étale embeddings are conjugate over every separably closed extension,
and the first image equals its centralizer there and over the base field. -/
def MaximalEtaleGeometricComparisonStatement : Prop :=
  ∀ (k A B : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Etale k A]
    [FiniteDimensional k A] [Ring B] [Algebra k B] [FiniteDimensional k B]
    [Algebra.IsCentral k B] [IsSimpleRing B],
    Module.finrank k B = Module.finrank k A ^ 2 →
    ∀ f g : A →ₐ[k] B, Function.Injective f → Function.Injective g →
      (∀ (L : Type u) [Field L] [Algebra k L] [IsSepClosed L],
        let fL := Algebra.TensorProduct.map (AlgHom.id L L) f
        let gL := Algebra.TensorProduct.map (AlgHom.id L L) g
        (∃ u : (L ⊗[k] B)ˣ, ∀ y, gL y = u * fL y * ↑u⁻¹) ∧
          ∀ x, (∀ y, x * fL y = fL y * x) → ∃ y, fL y = x) ∧
        ∀ x, (∀ y, x * f y = f y * x) → ∃ y, f y = x

theorem maximalEtaleGeometricComparison : MaximalEtaleGeometricComparisonStatement.{u} := by
  intro k A B _ _ _ _ _ _ _ _ _ _ hdim f g hf hg
  exact ⟨fun L _ _ _ => maximalEtaleEmbedding_geometricComparison L hdim f g hf hg,
    fun x hx => maximalEtaleEmbedding_selfCentralizer hdim f hf x hx⟩

end Langlands.CentralSimple
