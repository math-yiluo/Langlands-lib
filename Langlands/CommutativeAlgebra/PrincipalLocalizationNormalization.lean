import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Noetherian.Basic

/-! # Descent of normalization inside a principal localization -/

noncomputable section

namespace Langlands.CommutativeAlgebra

open IsLocalization TensorProduct

variable {A B S T : Type*} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra A B] [Algebra A S] [Algebra B T] [Algebra A T] [IsScalarTower A B T]
  {s : A} [Away s S] [Away (algebraMap A B s) T]

private theorem isInteger_of_isInteger_awayMap [Module.FaithfullyFlat A B]
    (hs : s ∈ nonZeroDivisors A) (g : S →ₐ[A] T) (z : S)
    (hz : IsInteger B (g z)) : IsInteger A z := by
  have hsB : algebraMap A B s ∈ nonZeroDivisors B := by
    refine mem_nonZeroDivisors_iff_left.mpr fun b hb => ?_
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) hs
      (show s • b = s • (0 : B) by rw [Algebra.smul_def, hb, smul_zero])
  have hinj : Function.Injective (algebraMap B T) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hsB)
  obtain ⟨n, a, ha⟩ := Away.surj s z
  obtain ⟨b, hb⟩ := hz
  have he : b * algebraMap A B s ^ n = algebraMap A B a := by
    apply hinj
    simpa only [map_mul, map_pow, hb, ← IsScalarTower.algebraMap_apply A B T,
      g.commutes] using congrArg g ha
  have hamem : a ∈ Ideal.span {s ^ n} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {s ^ n})]
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, map_pow]
    exact Ideal.mem_span_singleton'.mpr ⟨b, he⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hamem
  refine ⟨c, ((Away.algebraMap_isUnit (S := S) s).pow n).mul_left_inj.mp ?_⟩
  calc
    algebraMap A S c * algebraMap A S s ^ n = algebraMap A S (c * s ^ n) := by
      rw [map_mul, map_pow]
    _ = z * algebraMap A S s ^ n := by rw [hc, ha]

private theorem exists_common_denominator {t : B} [Away t T]
    [Module.Finite B (integralClosure B T)] :
    ∃ n : ℕ, ∀ b : integralClosure B T, IsInteger B (t ^ n • (b : T)) := by
  obtain ⟨F, hF⟩ := Module.Finite.fg_top (R := B) (M := integralClosure B T)
  obtain ⟨⟨d, k, hk⟩, hd⟩ :=
    exist_integer_multiples (.powers t) F (fun b : integralClosure B T => (b : T))
  subst d
  let f : integralClosure B T →ₗ[B] T := t ^ k • (integralClosure B T).val.toLinearMap
  let M := LinearMap.range (Algebra.ofId B T).toLinearMap
  have hle : Submodule.span B (F : Set (integralClosure B T)) ≤ M.comap f :=
    Submodule.span_le.mpr fun b hb => hd b hb
  rw [hF] at hle
  exact ⟨k, fun b => hle (Submodule.mem_top)⟩

private theorem finite_comap_integralClosure_away [IsNoetherianRing A]
    [Module.FaithfullyFlat A B] (hs : s ∈ nonZeroDivisors A)
    (g : S →ₐ[A] T) [Module.Finite B (integralClosure B T)] :
    Module.Finite A (((integralClosure B T).restrictScalars A).comap g) := by
  let C := ((integralClosure B T).restrictScalars A).comap g
  obtain ⟨n, hn⟩ := exists_common_denominator (t := algebraMap A B s) (T := T)
  let f : C →ₗ[A] S := s ^ n • C.val.toLinearMap
  let M := LinearMap.range (Algebra.ofId A S).toLinearMap
  have hM (z : C) : f z ∈ M := by
    apply isInteger_of_isInteger_awayMap (B := B) hs g
    have h := hn ⟨g z, z.property⟩
    simpa only [f, LinearMap.smul_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
      Algebra.smul_def, map_pow, map_mul, g.commutes, IsScalarTower.algebraMap_apply A B T]
      using h
  have : IsNoetherian A M := isNoetherian_of_fg_of_noetherian M (Submodule.fg_range _)
  apply Module.Finite.of_injective (f.codRestrict M hM)
  intro a b hab
  apply Subtype.ext
  have hab' : f a = f b := congrArg (fun v : M => (v : S)) hab
  exact ((Away.algebraMap_isUnit (S := S) s).pow n).mul_right_inj.mp
    (by simpa only [f, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      Subalgebra.val_apply, Algebra.smul_def, map_pow] using hab')

private theorem comap_integralClosure_away_eq [IsNoetherianRing A]
    [Module.FaithfullyFlat A B] (hs : s ∈ nonZeroDivisors A)
    (g : S →ₐ[A] T) [Module.Finite B (integralClosure B T)] :
    ((integralClosure B T).restrictScalars A).comap g = integralClosure A S := by
  let C := ((integralClosure B T).restrictScalars A).comap g
  have : Module.Finite A C := finite_comap_integralClosure_away hs g
  refine le_antisymm (fun z hz => ?_) (fun z hz => (hz.map g).tower_top)
  exact (IsIntegral.of_finite A (⟨z, hz⟩ : C)).map C.val

/-- In a faithfully flat extension, finiteness of the integral closure in a
principal localization descends when the localized element is a nonzerodivisor. -/
theorem finite_integralClosure_away_of_faithfullyFlat [IsNoetherianRing A]
    [Module.FaithfullyFlat A B] (hs : s ∈ nonZeroDivisors A)
    (g : S →ₐ[A] T) [Module.Finite B (integralClosure B T)] :
    Module.Finite A (integralClosure A S) := by
  rw [← comap_integralClosure_away_eq (B := B) hs g]
  exact finite_comap_integralClosure_away hs g

/-- The natural map from the base change of a relative integral closure to
the relative integral closure after base change. -/
def integralClosureBaseChangeHom (g : S →ₐ[A] T) :
    B ⊗[A] integralClosure A S →ₐ[B] integralClosure B T :=
  let φ := AlgHom.liftEquiv A B _ T (g.comp (integralClosure A S).val)
  φ.codRestrict _ fun z => (Algebra.IsIntegral.isIntegral (R := B) z).map φ

@[simp]
theorem integralClosureBaseChangeHom_tmul (g : S →ₐ[A] T) (b : B) (z : integralClosure A S) :
    (integralClosureBaseChangeHom g (b ⊗ₜ[A] z) : T) = b • g z := rfl

private theorem integralClosureBaseChangeHom_injective (p : A) [Away p S]
    [Away (algebraMap A B p) T] [Module.Flat A B] (g : S →ₐ[A] T) :
    Function.Injective (integralClosureBaseChangeHom (B := B) g) := by
  let : Algebra S T := g.toRingHom.toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  have : Algebra.IsPushout A B S T := Algebra.isPushout_of_isLocalization (.powers p) S B T
  let e := Algebra.IsPushout.equiv A B S T
  let l := (integralClosure A S).val.toLinearMap.lTensor B
  have he (v : B ⊗[A] integralClosure A S) :
      e (l v) = (integralClosureBaseChangeHom g v : T) := by
    induction v with
    | tmul b z =>
      rw [integralClosureBaseChangeHom_tmul, Algebra.smul_def]
      exact Algebra.IsPushout.equiv_tmul A B S T b (z : S)
    | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]
  intro x y h
  apply Module.Flat.lTensor_preserves_injective_linearMap (integralClosure A S).val.toLinearMap
    Subtype.val_injective
  apply e.injective
  exact (he x).trans ((congrArg Subtype.val h).trans (he y).symm)

/-- Suppose `A → B` is faithfully flat, `s` is a nonzerodivisor, the closure
over `B` is finite, and every element of `B` comes from `A` modulo every power
of `s`. The integral closure inside `A[1/s]` commutes with base change to `B`. -/
theorem bijective_integralClosureBaseChangeHom_away [IsNoetherianRing A]
    [Module.FaithfullyFlat A B] (hs : s ∈ nonZeroDivisors A) (g : S →ₐ[A] T)
    [Module.Finite B (integralClosure B T)]
    (happrox : ∀ (n : ℕ) (b : B), ∃ (a : A) (d : B),
      b = algebraMap A B a + d * algebraMap A B s ^ n) :
    Function.Bijective (integralClosureBaseChangeHom (B := B) g) := by
  refine ⟨integralClosureBaseChangeHom_injective s g, fun z => ?_⟩
  obtain ⟨n, b, hb⟩ := Away.surj (algebraMap A B s) (z : T)
  obtain ⟨a, d, hbd⟩ := happrox n b
  let w := IsLocalization.mk' S a (Submonoid.pow s n)
  have hw : w * algebraMap A S s ^ n = algebraMap A S a := by
    rw [← map_pow]
    exact IsLocalization.mk'_spec S a (Submonoid.pow s n)
  have hwg : g w * algebraMap B T (algebraMap A B s) ^ n =
      algebraMap B T (algebraMap A B a) := by
    simpa only [map_mul, map_pow, g.commutes, ← IsScalarTower.algebraMap_apply A B T] using
      congrArg g hw
  have hsum : g w + algebraMap B T d = z := by
    apply ((Away.algebraMap_isUnit (S := T) (algebraMap A B s)).pow n).mul_left_inj.mp
    rw [add_mul, hwg, hb, hbd, map_add, map_mul, map_pow]
  have hwint : w ∈ integralClosure A S := by
    rw [← comap_integralClosure_away_eq (B := B) hs g]
    change IsIntegral B (g w)
    rw [eq_sub_of_add_eq hsum]
    exact z.property.sub (isIntegral_algebraMap)
  refine ⟨1 ⊗ₜ[A] (⟨w, hwint⟩ : integralClosure A S) + algebraMap B _ d, ?_⟩
  apply Subtype.ext
  rw [map_add, AlgHom.commutes, Subalgebra.coe_add, integralClosureBaseChangeHom_tmul, one_smul]
  exact hsum

end Langlands.CommutativeAlgebra
