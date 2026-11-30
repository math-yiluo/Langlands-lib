import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Ramification index one from embeddings into a discrete valuation ring

Let `A` be a discrete valuation ring with fraction field `K`, `L / K` a finite separable
extension and `B` the integral closure of `A` in `L`. Let `Ω` be an algebraically closed field
over `K` and `H` a discrete valuation ring with an injective ring map `ι : H → Ω`. Suppose that
`φ : A → H` is a local homomorphism which lifts the composite `A → K → Ω` through `ι` (that is,
`ι ∘ φ` is that composite), that `φ` maps the maximal ideal of `A` outside the square of the
maximal ideal of `H` (a uniformizer goes to a uniformizer), and that every `K`-embedding of `L`
into `Ω` maps `B` into the image of `ι`. Then every prime of `B` over the maximal ideal of `A`
has ramification index `1`.
-/

noncomputable section

open IsLocalRing

namespace Langlands.CommutativeAlgebra

section EmbeddingHom

variable {A K L Ω H : Type*} [CommRing A] [Field K] [Field L] [Algebra K L] [Algebra A L]
  [Field Ω] [Algebra K Ω] [CommRing H]

/-- The ring map `B → H` induced by a `K`-embedding `τ : L → Ω` mapping the integral closure
`B` of `A` in `L` into the image of an injective ring map `ι : H → Ω`. -/
def integralClosureEmbeddingHom (ι : H →+* Ω) (hι : Function.Injective ι) (τ : L →ₐ[K] Ω)
    (hτ : ∀ b ∈ integralClosure A L, τ b ∈ ι.range) : integralClosure A L →+* H :=
  (RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)).symm.toRingHom.comp
    ((τ.toRingHom.comp (integralClosure A L).val.toRingHom).codRestrict ι.range
      fun b ↦ hτ b b.2)

/-- The map `integralClosureEmbeddingHom ι hι τ hτ` followed by `ι` is `τ` on the integral
closure. -/
theorem integralClosureEmbeddingHom_spec (ι : H →+* Ω) (hι : Function.Injective ι)
    (τ : L →ₐ[K] Ω) (hτ : ∀ b ∈ integralClosure A L, τ b ∈ ι.range) (b : integralClosure A L) :
    ι (integralClosureEmbeddingHom ι hι τ hτ b) = τ b := by
  change ι ((RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)).symm
    ⟨τ b, hτ b b.2⟩) = τ b
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hτ b b.2)

end EmbeddingHom

variable {A K L Ω H : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [CommRing H] [IsDomain H] [IsDiscreteValuationRing H]

/-- **Ramification index one from split embeddings.** Let `A` be a discrete valuation ring with fraction
field `K`, `L / K` finite separable, `Ω` an algebraically closed field over `K` and `H` a discrete
valuation ring embedded in `Ω` by `ι`. Suppose that `φ : A → H` is a local homomorphism compatible
with `ι` and the maps `A → K → Ω`, that the image of the maximal ideal of `A` is not contained in
the square of the maximal ideal of `H`, and that every `K`-embedding `L → Ω` maps the integral
closure of `A` in `L` into the image of `ι`. Then every prime of the integral closure lying over
the maximal ideal of `A` has ramification index `1`. -/
theorem ramificationIdx_eq_one_of_forall_algHom_mem_range
    (ι : H →+* Ω) (hι : Function.Injective ι) (φ : A →+* H) [IsLocalHom φ]
    (hφ : ∀ a, ι (φ a) = algebraMap K Ω (algebraMap A K a))
    (hφ2 : ¬ (maximalIdeal A).map φ ≤ maximalIdeal H ^ 2)
    (hsplit : ∀ τ : L →ₐ[K] Ω, ∀ b ∈ integralClosure A L, τ b ∈ ι.range)
    (P : Ideal (integralClosure A L)) [P.IsPrime] [P.LiesOver (maximalIdeal A)] :
    P.ramificationIdx A = 1 := by
  classical
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have : Module.Finite A (integralClosure A L) :=
    IsIntegralClosure.finite A K L (integralClosure A L)
  have : Module.IsTorsionFree A (integralClosure A L) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    intro a a' h
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A (integralClosure A L) L, h, ← IsScalarTower.algebraMap_apply]
  let τ' : (L →ₐ[K] Ω) → integralClosure A L →+* H := fun τ ↦
    integralClosureEmbeddingHom ι hι τ (hsplit τ)
  have hτ' : ∀ τ b, ι (τ' τ b) = τ b := fun τ b ↦
    integralClosureEmbeddingHom_spec ι hι τ (hsplit τ) b
  have hτA : ∀ τ, (τ' τ).comp (algebraMap A (integralClosure A L)) = φ := by
    intro τ
    ext a
    apply hι
    rw [RingHom.comp_apply, hτ', hφ, ← τ.commutes, ← IsScalarTower.algebraMap_apply]
    rfl
  have hkey : ∃ τ, P ≤ (maximalIdeal H).comap (τ' τ) := by
    by_contra! hne
    obtain ⟨τ₀⟩ : Nonempty (L →ₐ[K] Ω) := ⟨IsAlgClosed.lift⟩
    have hsub : ¬ ((P : Set (integralClosure A L)) ⊆ ⋃ τ ∈ (Finset.univ : Finset (L →ₐ[K] Ω)),
        ((maximalIdeal H).comap (τ' τ) : Set (integralClosure A L))) := by
      intro h
      obtain ⟨τ, -, hτ⟩ :=
        (Ideal.subset_union_prime τ₀ τ₀ fun τ _ _ _ ↦ Ideal.comap_isPrime _ _).mp h
      exact hne τ hτ
    rw [Set.not_subset] at hsub
    obtain ⟨b, hbP, hb⟩ := hsub
    simp only [Set.mem_iUnion, SetLike.mem_coe, Ideal.mem_comap, not_exists] at hb
    have hN : φ (Algebra.intNorm A (integralClosure A L) b) = ∏ τ, τ' τ b := by
      apply hι
      rw [hφ, Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_embeddings K Ω, map_prod]
      simp only [hτ']
      rfl
    have hNu : IsUnit (Algebra.intNorm A (integralClosure A L) b) := by
      rw [← isUnit_map_iff φ, hN]
      exact IsUnit.prod_univ_iff.mpr fun τ ↦
        IsLocalRing.notMem_maximalIdeal.mp (hb τ (Finset.mem_univ τ))
    have hmem :
        algebraMap A (integralClosure A L) (Algebra.intNorm A (integralClosure A L) b) ∈ P :=
      Ideal.mem_of_dvd _ (Algebra.dvd_algebraMap_intNorm_self A (integralClosure A L) b) hbP
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ hmem (hNu.map _))
  obtain ⟨τ, hτ⟩ := hkey
  have hA0 : maximalIdeal A ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (maximalIdeal A) P hA0]
  have hle : (maximalIdeal A).map (algebraMap A (integralClosure A L)) ≤ P :=
    Ideal.map_le_of_le_comap (P.over_def (maximalIdeal A)).le
  by_contra hne
  replace hne := (Ideal.ramificationIdx'_ne_one_iff hle).mp hne
  apply hφ2
  calc (maximalIdeal A).map φ
        = ((maximalIdeal A).map (algebraMap A (integralClosure A L))).map (τ' τ) := by
          rw [Ideal.map_map, hτA]
    _ ≤ (P ^ 2).map (τ' τ) := Ideal.map_mono hne
    _ = P.map (τ' τ) ^ 2 := Ideal.map_pow _ _ _
    _ ≤ maximalIdeal H ^ 2 := Ideal.pow_right_mono (Ideal.map_le_of_le_comap hτ) 2

end Langlands.CommutativeAlgebra
