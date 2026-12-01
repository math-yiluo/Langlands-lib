import Langlands.Algebra.InvariantAdjointIdempotentLift
import Langlands.Algebra.QuotientEndomorphismReduction
import Langlands.Algebra.SkewPairingEndAdjoint

/-! # Lifting an invariant self-annihilating summand of a module -/

namespace Langlands.Algebra

open scoped TensorProduct
open IdealTensorRelation

variable {R M M₀ : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  [Module ℚ M] [IsScalarTower ℚ R M]
  (I : Ideal R) [AddCommGroup M₀] [Module (R ⧸ I) M₀] [Module ℚ M₀]
  [IsScalarTower ℚ (R ⧸ I) M₀] (E : (R ⧸ I) ⊗[R] M ≃ₗ[R ⧸ I] M₀)
  (B : M ≃ₗ[R] Module.Dual R M) (B₀ : M₀ ≃ₗ[R ⧸ I] Module.Dual (R ⧸ I) M₀)
  (hB : ∀ x y, B x y = -B y x) (hB₀ : ∀ x y, B₀ x y = -B₀ y x)
  (hreduce : ∀ x y, B₀ (quotientModuleMap I E x) (quotientModuleMap I E y) = Ideal.Quotient.mk I (B x y))

include hB hB₀ hreduce in
/-- Reduction commutes with the adjoints for compatible perfect pairings. -/
lemma quotientEndMap_adjoint (f : Module.End R M) :
    quotientEndMap I E (skewPairingAdjoint B f) = skewPairingAdjoint B₀ (quotientEndMap I E f) := by
  ext y
  obtain ⟨y, rfl⟩ := quotientModuleMap_surjective I E y
  rw [quotientEndMap_apply]
  apply eq_of_skewPairing_right B₀ hB₀
  intro x
  obtain ⟨x, rfl⟩ := quotientModuleMap_surjective I E x
  rw [hreduce, skewPairingAdjoint_right B hB, skewPairingAdjoint_right B₀ hB₀,
    quotientEndMap_apply, hreduce]

omit [Algebra ℚ R] [Module ℚ M] [IsScalarTower ℚ R M] [Module ℚ M₀] [IsScalarTower ℚ (R ⧸ I) M₀] in
include hB in
/-- The image of an idempotent is self-annihilating when the adjoint of the
idempotent is its complement. -/
lemma mem_range_iff_annihilates_of_adjoint_complement (p : Module.End R M) (hp : IsIdempotentElem p)
    (hs : skewPairingAdjoint B p = 1 - p) (y : M) :
    y ∈ p.range ↔ ∀ x ∈ p.range, B x y = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ _ ⟨v, rfl⟩
    rw [← skewPairingAdjoint_right B hB, hs]
    change B v (p w - p (p w)) = 0
    rw [show p (p w) = p w from DFunLike.congr_fun hp w, sub_self, map_zero]
  · intro hy
    have h : skewPairingAdjoint B p y = 0 := by
      apply eq_of_skewPairing_right B hB
      intro x
      rw [skewPairingAdjoint_right B hB, map_zero]
      exact hy _ (LinearMap.mem_range_self _ _)
    rw [hs, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h
    exact ⟨y, h.symm⟩

/-- Membership in the range of the reduced endomorphism is equivalent to
membership in the original range up to the multiples of the base ideal. -/
lemma quotientModuleMap_mem_range_iff (p : Module.End R M) (x : M) :
    quotientModuleMap I E x ∈ (quotientEndMap I E p).range ↔
      x ∈ p.range ⊔ I • (⊤ : Submodule R M) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := quotientModuleMap_surjective I E z
    rw [quotientEndMap_apply] at hz
    have hd : (1 : R ⧸ I) ⊗ₜ[R] (x - p y) = 0 := by
      apply E.injective
      rw [map_zero, TensorProduct.tmul_sub, map_sub, ← quotientModuleMap, ← quotientModuleMap, hz, sub_self]
    exact Submodule.mem_sup.mpr ⟨p y, ⟨y, rfl⟩, x - p y,
      (one_tmul_eq_zero_iff I _).mp hd, by rw [add_comm, sub_add_cancel]⟩
  · intro hx
    obtain ⟨_, ⟨y, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨quotientModuleMap I E y, ?_⟩
    rw [quotientEndMap_apply]
    change E ((1 : R ⧸ I) ⊗ₜ[R] p y) = E (1 ⊗ₜ[R] (p y + w))
    rw [TensorProduct.tmul_add, (one_tmul_eq_zero_iff I w).mpr hw, add_zero]

variable {D : Type*} [Ring D] [Algebra ℚ D] [StarRing D] [FiniteDimensional ℚ D] [IsSimpleRing D]
  (ρ : D →ₐ[ℚ] Module.End R M) (hρ : ∀ a x y, B (ρ a x) y = B x (ρ (star a) y))
  {L N : Submodule (R ⧸ I) M₀} (hLN : IsCompl L N)
  (hL : ∀ y, y ∈ L ↔ ∀ x ∈ L, B₀ x y = 0)
  (hstable : ∀ a x, x ∈ L → quotientEndMap I E (ρ a) x ∈ L)

include hB hB₀ hreduce hρ hLN hL hstable in
/-- A direct summand of a quotient lifts to an invariant self-annihilating
summand when the rational action is adjoint-compatible and the kernel is square-zero. -/
theorem exists_invariant_isotropic_idempotent_lift [Module.Free R M] (hI : I * I = ⊥) :
    ∃ p : Module.End R M, IsIdempotentElem p ∧ (quotientEndMap I E p).range = L ∧
      skewPairingAdjoint B p = 1 - p ∧ ∀ a, ρ a * p = p * ρ a := by
  let : StarRing (Module.End R M) := skewPairingStarRing B hB
  let : StarRing (Module.End (R ⧸ I) M₀) := skewPairingStarRing B₀ hB₀
  let d := quotientEndMap I E
  have hStar (f : Module.End R M) : d (star f) = star (d f) :=
    quotientEndMap_adjoint I E B B₀ hB hB₀ hreduce f
  have hρStar (a : D) : ρ (star a) = star (ρ a) := by
    ext y
    apply eq_of_skewPairing_right B hB
    intro x
    change B x (ρ (star a) y) = B x (skewPairingAdjoint B (ρ a) y)
    rw [skewPairingAdjoint_right B hB, hρ]
  let q := L.projection N hLN
  have hq (a : D) : q * ((d.comp ρ) a * q) = (d.comp ρ) a * q := by
    ext x
    exact L.projection_apply_of_mem_left hLN (hstable a _ (L.projection_apply_mem hLN x))
  obtain ⟨e, he, hqe, heq, hestar, hcomm⟩ := exists_commuting_complementary_projection
    (d.comp ρ) (fun a => (congrArg d (hρStar a)).trans (hStar _)) q
    (skewPairingAdjoint_projection_mul B₀ hB₀ hLN hL)
    (projection_mul_one_sub_skewPairingAdjoint B₀ hB₀ hLN hL) hq
  obtain ⟨p, hp, hpe, hpstar, hpcomm⟩ := exists_lift_commuting_idempotent_star_eq_one_sub
    ρ hρStar d (quotientEndMap_surjective I E) hStar (quotientEndMap_sq_eq_zero I E hI)
    e he hestar hcomm
  refine ⟨p, hp, ?_, hpstar, hpcomm⟩
  change (d p).range = L
  rw [hpe, ← Submodule.range_projection hLN]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e x, DFunLike.congr_fun hqe x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨q x, DFunLike.congr_fun heq x⟩

end Langlands.Algebra
