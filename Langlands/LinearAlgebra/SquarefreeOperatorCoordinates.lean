import Langlands.Algebra.ProductFieldModuleTrace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Field coordinates for an operator with squarefree minimal polynomial -/

noncomputable section

universe u

namespace Langlands.LinearAlgebra

open Langlands.Algebra Module Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

private def summandCoordinates [DecidableEq ι] (ρ : (∀ i, L i) →ₐ[K] End K V) :
    V ≃ₗ[K] ∀ i, productFieldSummand ρ i where
  toFun v i := ⟨ρ (Pi.single i (1 : L i)) v, v, rfl⟩
  invFun v := ∑ i, (v i : V)
  map_add' v w := funext fun i => Subtype.ext (map_add _ v w)
  map_smul' a v := funext fun i => Subtype.ext (map_smul _ a v)
  left_inv v := by
    change ∑ i, ρ (Pi.single i (1 : L i)) v = v
    rw [← LinearMap.sum_apply, ← map_sum, Finset.univ_sum_single (fun i => (1 : L i))]
    change ρ 1 v = v
    rw [map_one]
    rfl
  right_inv v := by
    funext i
    apply Subtype.ext
    change ρ (Pi.single i (1 : L i)) (∑ j, (v j : V)) = (v i : V)
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨w, hw⟩ := (v i).property
      change ρ (Pi.single i (1 : L i)) w = (v i : V) at hw
      rw [← hw, ← Module.End.mul_apply, ← map_mul, ← Pi.single_mul, one_mul]
    · intro j _ hji
      obtain ⟨w, hw⟩ := (v j).property
      change ρ (Pi.single j (1 : L j)) w = (v j : V) at hw
      rw [← hw, ← Module.End.mul_apply, ← map_mul, ← Pi.single_mul_left,
        Pi.single_eq_of_ne hji.symm, mul_zero, Pi.single_zero, map_zero]
      rfl
    · simp

/-- A faithful action of a finite product of fields is scalar in suitable block coordinates. -/
theorem exists_productField_coordinates [FiniteDimensional K V]
    (ρ : (∀ i, L i) →ₐ[K] End K V) (hρ : Function.Injective ρ) :
    ∃ (d : ι → ℕ) (_ : ∀ i, 0 < d i) (e : V ≃ₗ[K] ∀ i, Fin (d i) → L i),
      ∀ a v i, e (ρ a v) i = a i • e v i := by
  classical
  let W (i : ι) := productFieldSummand ρ i
  let inst (i : ι) : Module (L i) (W i) := productFieldSummandModule ρ i
  let tower (i : ι) : IsScalarTower K (L i) (W i) := productFieldSummand_isScalarTower ρ i
  let fd (i : ι) : FiniteDimensional (L i) (W i) :=
    Module.Finite.of_restrictScalars_finite K (L i) (W i)
  let d (i : ι) := finrank (L i) (W i)
  have hd (i : ι) : 0 < d i := by
    apply Module.finrank_pos_iff.mpr
    by_contra! h
    have he : ρ (Pi.single i (1 : L i)) = ρ 0 := by
      rw [map_zero]
      apply LinearMap.ext
      intro v
      exact congrArg (fun w : W i => (w : V))
        (Subsingleton.elim (⟨_, v, rfl⟩ : W i) 0)
    have he' := congrFun (hρ he) i
    simp at he'
  let b (i : ι) : W i ≃ₗ[L i] (Fin (d i) → L i) := (Module.finBasis (L i) (W i)).equivFun
  let e := (summandCoordinates ρ).trans
    (LinearEquiv.piCongrRight fun i => (b i).restrictScalars K)
  refine ⟨d, hd, e, fun a v i => ?_⟩
  change b i (summandCoordinates ρ (ρ a v) i) = a i • b i (summandCoordinates ρ v i)
  rw [← map_smul]
  apply congrArg (b i)
  apply Subtype.ext
  change ρ (Pi.single i (1 : L i)) (ρ a v) =
    ρ (Pi.single i (a i)) (ρ (Pi.single i (1 : L i)) v)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    ← Pi.single_mul, ← Pi.single_mul_left, one_mul, mul_one]

/-- The irreducible factors of the minimal polynomial give a product of fields,
with the operator acting as a generating tuple in positive block dimensions. -/
def SquarefreeOperatorCoordinates (K : Type u) [Field K] (V : Type*) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] : Prop :=
  ∀ T : End K V, Squarefree (minpoly K T) →
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra K (L i)) (_ : ∀ i, FiniteDimensional K (L i))
      (d : ι → ℕ) (_ : ∀ i, 0 < d i) (x : ∀ i, L i) (e : V ≃ₗ[K] ∀ i, Fin (d i) → L i),
      Function.Surjective (aeval x : K[X] →ₐ[K] (∀ i, L i)) ∧
      (∀ p : K[X], aeval x p = 0 ↔ aeval T p = 0) ∧
      ∀ v i, e (T v) i = x i • e v i

theorem squarefreeOperatorCoordinates (K : Type u) [Field K] (V : Type*) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] : SquarefreeOperatorCoordinates K V := by
  classical
  intro T hT
  let p := minpoly K T
  let A := AdjoinRoot p
  let : FiniteDimensional K A := (AdjoinRoot.powerBasis hT.ne_zero).finite
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : IsReduced A := (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp hT.isRadical)
  let ι := MaximalSpectrum A
  let : Fintype ι := Fintype.ofFinite ι
  let L (i : ι) := A ⧸ i.asIdeal
  let field (i : ι) : Field (L i) := Ideal.Quotient.field i.asIdeal
  let fd (i : ι) : FiniteDimensional K (L i) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom K A (L i)).toLinearMap
      Ideal.Quotient.mk_surjective
  let f : A ≃ₐ[K] (∀ i, L i) := (IsArtinianRing.equivPi A).restrictScalars K
  let φ : A →ₐ[K] End K V := Ideal.Quotient.liftₐ _ (aeval T) (by
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    rw [map_mul, minpoly.aeval, mul_zero])
  have hφ (q : K[X]) : φ (AdjoinRoot.mk p q) = aeval T q := rfl
  have hinj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    exact AdjoinRoot.mk_eq_zero.mpr (minpoly.dvd K T (by rwa [hφ] at ha))
  let ρ := φ.comp f.symm.toAlgHom
  have hρ : Function.Injective ρ := hinj.comp f.symm.injective
  obtain ⟨d, hd, e, he⟩ := exists_productField_coordinates ρ hρ
  let x := f (AdjoinRoot.root p)
  have hx (q : K[X]) : aeval x q = f (AdjoinRoot.mk p q) := by
    unfold x
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
  refine ⟨ι, inferInstance, L, field, inferInstance, fd, d, hd, x, e, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (f.symm y)
    exact ⟨q, by rw [hx, hq, f.apply_symm_apply]⟩
  · intro q
    rw [hx, ← hφ, ← map_zero f, ← map_zero φ, f.injective.eq_iff, hinj.eq_iff]
  · have h : ρ x = T := by
      change φ (f.symm (f (AdjoinRoot.root p))) = T
      rw [f.symm_apply_apply]
      exact (hφ X).trans (aeval_X T)
    simpa only [h] using he x

end Langlands.LinearAlgebra
