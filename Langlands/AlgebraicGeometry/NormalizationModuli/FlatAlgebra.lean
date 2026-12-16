import Langlands.AlgebraicGeometry.NormalizationModuli.BoundedAlgebra
import Langlands.Algebra.GenericFlatness
import Langlands.AnthropicFLT.Theorems.Thm_Module_Flat_ker_of_surjective_of_flat

/-! # Flatness of numerator ideals, products and bounded algebras -/

open Module

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

private lemma flat_left {L M N : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : L →ₗ[A] M) (g : M →ₗ[A] N) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) [Flat A M] [Flat A N] : Flat A L := by
  have : Flat A (LinearMap.ker g) := Flat.ker_of_surjective_of_flat g hg
  exact Flat.of_linearEquiv ((LinearEquiv.ofInjective f hf).trans
    (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hfg).symm))

variable (A) [Algebra A B]

/-- A presentation of an ideal by a module induces the corresponding sequence of
quotients after taking the inverse image of a smaller ideal. -/
private lemma quotient_sequence {M : Type u} [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] (u : M →ₗ[B] B) (K : Submodule B M) (R L : Ideal B)
    (h : R ≤ L) (hu : LinearMap.range u = L) (hk : Submodule.comap u R = K) :
    ∃ (v : M ⧸ K →ₗ[A] B ⧸ R) (w : B ⧸ R →ₗ[A] B ⧸ L),
      Function.Injective v ∧ Function.Surjective w ∧ Function.Exact v w := by
  let v := K.mapQ R u hk.ge
  let w := R.mapQ L (LinearMap.id : B →ₗ[B] B) h
  refine ⟨v.restrictScalars A, w.restrictScalars A, ?_, ?_, ?_⟩
  · change Function.Injective v
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hk, Submodule.mkQ_map_self]
  · change Function.Surjective w
    rw [← LinearMap.range_eq_top, Submodule.range_mapQ, LinearMap.range_id,
      Submodule.map_top, Submodule.range_mkQ]
  · change Function.Exact v w
    rw [LinearMap.exact_iff, Submodule.ker_mapQ, Submodule.range_mapQ, hu]
    rfl

theorem flat_ideal [Flat A B] (I : Ideal B) [Flat A (B ⧸ I)] : Flat A I :=
  flat_left (I.subtype.restrictScalars A) (I.mkQ.restrictScalars A) Subtype.val_injective
    I.mkQ_surjective (by
      change Function.Exact I.subtype I.mkQ
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])

/-- The product with a regular principal ideal has flat quotient if the two
factors do. -/
theorem flat_quotient_mul {d : B} (hd : IsLeftRegular d) (I : Ideal B)
    [Flat A (B ⧸ I)] [Flat A (B ⧸ Ideal.span {d})] : Flat A (B ⧸ (Ideal.span {d} * I)) := by
  let u := LinearMap.mulLeft B d
  have hr : LinearMap.range u = Ideal.span {d} := by
    ext x
    rw [LinearMap.mem_range, Ideal.mem_span_singleton]
    exact exists_congr fun y => eq_comm
  have hk : Submodule.comap u (Ideal.span {d} * I) = I := by
    ext x
    change d * x ∈ Ideal.span {d} * I ↔ x ∈ I
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨fun ⟨y, hy, he⟩ => hd he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  obtain ⟨v, w, hv, hw, he⟩ := quotient_sequence A u I (Ideal.span {d} * I)
    (Ideal.span {d}) Ideal.mul_le_left hr hk
  exact Langlands.Algebra.GenericFlatness.flat_of_exact v w hv hw he

namespace IsBounded

variable [Algebra B C] [Algebra A C] [IsScalarTower A B C] {d : B} {I : Ideal B}
  (h : IsBounded (algebraMap B C) d I)
include h

/-- Flatness of the extension from flatness of the original algebra and of
the quotient by the numerator ideal. -/
theorem flat [Flat A B] [Flat A (B ⧸ I)] : Flat A C := by
  have := flat_ideal A I
  obtain ⟨e, -⟩ := h.exists_linearEquiv
  exact Flat.of_linearEquiv (e.restrictScalars A)

/-- Flatness of the pulled back divisor in a bounded algebra. -/
theorem flat_quotient [Flat A (B ⧸ I)] [Flat A (B ⧸ Ideal.span {d})] :
    Flat A (C ⧸ Ideal.span {algebraMap B C d}) := by
  have hd : IsLeftRegular d := by
    intro a b he
    change d * a = d * b at he
    have H := congrArg (algebraMap B C) he
    rw [map_mul, map_mul] at H
    exact h.injective (h.regular H)
  have := flat_quotient_mul A hd I
  obtain ⟨e, -⟩ := h.exists_linearEquiv
  let u := I.subtype.comp e.toLinearMap
  let K : Ideal C := Ideal.span {algebraMap B C d}
  have hu : LinearMap.range u = I := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hk : Submodule.comap u (Ideal.span {d} * I) = K.restrictScalars B := by
    ext c
    change (e c).val ∈ Ideal.span {d} * I ↔ c ∈ Ideal.span {algebraMap B C d}
    rw [Ideal.mem_span_singleton_mul, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
      refine ⟨z, e.injective ?_⟩
      rw [← Algebra.smul_def, map_smul, hz]
      exact Subtype.ext he.symm
    · rintro ⟨z, rfl⟩
      refine ⟨_, (e z).property, ?_⟩
      rw [← Algebra.smul_def, map_smul]
      rfl
  obtain ⟨v, w, hv, hw, he⟩ := quotient_sequence A u (K.restrictScalars B)
    (Ideal.span {d} * I) I Ideal.mul_le_right hu hk
  have := flat_left v w hv hw he
  exact Flat.of_linearEquiv ((Submodule.Quotient.restrictScalarsEquiv B K).symm.restrictScalars A)

end IsBounded

end Langlands.AlgebraicGeometry.NormalizationModuli
