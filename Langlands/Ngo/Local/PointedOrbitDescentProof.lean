import Langlands.Ngo.Local.PointedOrbitDescent
import Langlands.Algebra.GaloisAlgebraDescent
import Mathlib.Algebra.BigOperators.Pi

/-! # Interpolation and descent on a pointed orbit -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open GaloisAlgebraDescent Polynomial

universe u v w z t r

private theorem interpolate {L : Type w} [Field L] {W : Type z} [Fintype W]
    {A : Type*} [CommRing A] [Algebra L A] (e : A →ₐ[L] (W → L))
    (h : ∀ i j : W, i ≠ j → ∃ a, e a i ≠ e a j) : Function.Surjective e := by
  classical
  have delta (i : W) : ∃ b, e b i = 1 ∧ ∀ j, j ≠ i → e b j = 0 := by
    have sep (j : W) : ∃ b, e b i = 1 ∧ (j ≠ i → e b j = 0) := by
      by_cases hij : i = j
      · exact ⟨1, by simp, fun hji => (hji hij.symm).elim⟩
      obtain ⟨a, ha⟩ := h i j hij
      refine ⟨(e a i - e a j)⁻¹ • (a - algebraMap L A (e a j)), ?_, ?_⟩
      · rw [map_smul, map_sub, e.commutes]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr ha)
      · intro _
        rw [map_smul, map_sub, e.commutes]
        change _ * (e a j - e a j) = 0
        rw [sub_self, mul_zero]
    choose b hb hz using sep
    refine ⟨∏ j, b j, ?_, ?_⟩
    · rw [map_prod, Finset.prod_apply]
      exact Finset.prod_eq_one fun j _ => hb j
    · intro j hj
      rw [map_prod, Finset.prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j hj)
  choose b hb hz using delta
  intro p
  refine ⟨∑ i, p i • b i, ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [hb]
  · intro i _ hij
    simp [hz i j (Ne.symm hij)]
  · simp

variable {F : Type u} [Field F] {C : Type v} [CommRing C] [Algebra F C]
    {L : Type w} [Field L] [Algebra F L] {W : Type z} [Group W]
    (ρ : W →* (C →ₐ[F] C)) (x : C →ₐ[F] L)

private def splitEval : L ⊗[F] C →ₐ[L] (W → L) :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (orbitEvaluation ρ x) (fun _ _ => Commute.all _ _)

private theorem splitEval_tmul (l : L) (a : C) (w : W) :
    splitEval ρ x (l ⊗ₜ[F] a) w = l * x (ρ w a) := rfl

private theorem splitEval_base (a : C) :
    splitEval ρ x (Algebra.TensorProduct.includeRight a) = orbitEvaluation ρ x a := by
  funext w
  change splitEval ρ x (1 ⊗ₜ[F] a) w = _
  rw [splitEval_tmul, one_mul]
  rfl

private theorem splitEval_bijective [Finite W] [FiniteDimensional F C]
    (hd : Module.finrank F C = Nat.card W) (hx : Function.Injective (fun w => x.comp (ρ w))) :
    Function.Bijective (splitEval ρ x) := by
  classical
  let _ := Fintype.ofFinite W
  have hs : Function.Surjective (splitEval ρ x) := by
    apply interpolate
    intro i j hij
    by_contra! h
    apply hij
    apply hx
    ext a
    have he := h (1 ⊗ₜ[F] a)
    rw [splitEval_tmul, splitEval_tmul, one_mul, one_mul] at he
    exact he
  refine ⟨?_, hs⟩
  have hr : Module.finrank L (L ⊗[F] C) = Module.finrank L (W → L) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, hd, Nat.card_eq_fintype_card]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (splitEval ρ x).toLinearMap) hr).mpr hs

private theorem conjugate_eval (σ : L ≃ₐ[F] L) (g : W) (hσ : ∀ a, σ (x a) = x (ρ g a))
    (y : L ⊗[F] C) (w : W) :
    splitEval ρ x (coefficientConjugate F L C σ y) (g * w) = σ (splitEval ρ x y w) := by
  induction y using TensorProduct.inductionOn with
  | tmul l a =>
    rw [coefficientConjugate_tmul, splitEval_tmul, splitEval_tmul, map_mul, map_mul, hσ]
    rfl
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

private theorem integral_iff [Finite W] (hinj : Function.Injective (orbitEvaluation ρ x))
    (R : Type r) [CommRing R] [Algebra R F] [Algebra R C] [Algebra R L]
    [IsScalarTower R F C] [IsScalarTower R F L] (a : C) :
    IsIntegral R a ↔ ∀ w, IsIntegral R (x (ρ w a)) := by
  classical
  let _ := Fintype.ofFinite W
  refine ⟨fun ha w => ha.map (x.comp (ρ w)), ?_⟩
  intro h
  choose p hm hp using h
  refine ⟨∏ w, p w, monic_prod_of_monic _ _ (fun w _ => hm w), ?_⟩
  apply hinj
  rw [map_zero]
  funext w
  change ((x.comp (ρ w)).restrictScalars R) (aeval a (∏ i, p i)) = 0
  rw [← aeval_algHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ w) (hp w)

theorem pointedOrbitDescent : PointedOrbitDescentStatement.{u,v,w,z,t,r} := by
  intro F _ C _ _ _ L _ _ _ _ W _ _ I _ ρ x θ π hd hx hθ hπ
  obtain ⟨he, hs⟩ := splitEval_bijective ρ x hd hx
  have hinj : Function.Injective (orbitEvaluation ρ x) := by
    intro a b hab
    apply Algebra.TensorProduct.includeRight_injective (algebraMap F L).injective
    apply he
    rwa [splitEval_base, splitEval_base]
  refine ⟨hinj, ?_, integral_iff ρ x hinj⟩
  intro p
  constructor
  · rintro ⟨a, rfl, _⟩ i w
    change θ i (x (ρ w a)) = x (ρ (π i * w) a)
    rw [hπ, map_mul]
    rfl
  · intro hp
    obtain ⟨y, hy⟩ := hs p
    have hy' : y ∈ (Algebra.TensorProduct.includeRight : C →ₐ[F] L ⊗[F] C).range := by
      rw [mem_range_includeRight_iff]
      intro σ
      obtain ⟨i, rfl⟩ := hθ σ
      apply he
      funext v
      obtain ⟨w, rfl⟩ := (Equiv.mulLeft (π i)).surjective v
      change splitEval ρ x _ (π i * w) = splitEval ρ x y (π i * w)
      rw [conjugate_eval ρ x (θ i) (π i) (hπ i), hy, hp]
    obtain ⟨a, rfl⟩ := hy'
    have ha := (splitEval_base ρ x a).symm.trans hy
    exact ⟨a, ha, fun b hb => hinj (hb.trans ha.symm)⟩

end Langlands.Ngo.Local
