import Langlands.AbelianVariety.FiniteField.TateMixedSurjectivity
import Langlands.AbelianVariety.TateHomComparison
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # Tate's integral homomorphism theorem over a finite field -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsAbelianVariety Module
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianVariety

open AbelianScheme

variable {k : Type u} [Field k]

private theorem finite_end0_field (X : AbelianScheme (Spec (.of k))) :
    Module.Finite ℚ (AbelianScheme.End0 X) := by
  let := (homFiniteFreeField k X X).2
  let : Module.Finite ℚ (AbelianScheme.Hom0 X X) :=
    inferInstanceAs (Module.Finite ℚ (ℚ ⊗[ℤ] (X ⟶ X)))
  exact Module.Finite.equiv
    (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of X)).symm

variable (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
  [IsAbelianVariety A] [IsAbelianVariety B] (ℓ : ℕ) [Fact ℓ.Prime]

private def tateComparison :
    ℤ_[ℓ] ⊗[ℤ] Hom A B →ₗ[ℤ_[ℓ]] tateModuleHomGal ℓ A B :=
  (tateHomComparison A B ℓ).codRestrict (tateModuleHomGal ℓ A B) fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a f =>
      rw [tateHomComparison_tmul]
      exact (tateModuleHomGal ℓ A B).smul_mem _ (tateModuleMap_mem_homGal ℓ f)
    | add z w hz hw =>
      rw [map_add]
      exact add_mem hz hw

private theorem surjective_of_torsionFree_quotient_of_finrank_le
    {R U Z W : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup Z] [Module R Z] [Module.Finite R Z]
    [AddCommGroup W] [Module R W] (C : U →ₗ[R] Z) (N : Submodule R W)
    [Module.IsTorsionFree R (W ⧸ N)] (i : Z →ₗ[R] W)
    (hcomap : N.comap i = C.range) (hinj : Function.Injective C)
    (hfin : finrank R Z ≤ finrank R U) : Function.Surjective C := by
  let q := Submodule.mapQ C.range N i (le_of_eq hcomap.symm)
  have hq : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hcomap, Submodule.mkQ_map_self]
  let := hq.moduleIsTorsionFree q q.map_smul
  have hrank := (LinearEquiv.ofInjective C hinj).finrank_eq
  have hquot := C.range.finrank_quotient_add_finrank
  have hzero : finrank R (Z ⧸ C.range) = 0 := by omega
  have hsub := (Module.finrank_eq_zero_iff_of_free _ _).mp hzero
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub)

set_option backward.isDefEq.respectTransparency false in
private theorem tateComparison_bijective_of_finrank_le (hℓ : (ℓ : k) ≠ 0)
    (hfin : finrank ℤ_[ℓ] (tateModuleHomGal ℓ A B) ≤
      finrank ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] Hom A B)) :
    Function.Bijective (tateComparison A B ℓ) := by
  let C := tateComparison A B ℓ
  let M := tateHomComparison A B ℓ
  let i := (tateModuleHomGal ℓ A B).subtype
  obtain ⟨hM, hT⟩ := tateHomComparison_injective_torsionFree A B ℓ hℓ
  have hinj : Function.Injective C := by
    intro x y h
    exact hM (congrArg i h)
  refine ⟨hinj, ?_⟩
  have hcomap : M.range.comap i = C.range := by
    apply Submodule.ext
    intro x
    change (∃ y, M y = i x) ↔ ∃ y, C y = x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
  let := hT
  let := (tateModuleHomGal_free_finite A B ℓ hℓ).2
  exact surjective_of_torsionFree_quotient_of_finrank_le (R := ℤ_[ℓ])
    (Z := ↥(tateModuleHomGal ℓ A B)) C M.range i hcomap hinj hfin

set_option backward.isDefEq.respectTransparency false in
/-- The integral Galois-equivariant Tate comparison for abelian varieties over a finite field. -/
theorem tateTheorem : TateTheoremStatement.{u} := by
  intro k _ _ ℓ _ hℓ A B _ _ _ _
  let X := toAbelianScheme A
  let Y := toAbelianScheme B
  let P := AbelianScheme.prod X Y
  let := finite_end0_field X
  let := finite_end0_field Y
  let := finite_end0_field P
  let := (homFiniteFreeField k X Y).1
  let := (homFiniteFreeField k X Y).2
  obtain ⟨p, _, hp, hs⟩ := exists_rationalTateFrobenius_split P ∅
  let : Fact p.val.Prime := ⟨p.property⟩
  have hfin : finrank ℤ_[ℓ] (tateModuleHomGal ℓ A B) ≤
      finrank ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] Hom A B) := by
    rw [finrank_tateModuleHomGal_eq A B ℓ p.val hℓ hp,
      finrank_tateModuleHomGal_eq_finrank_rationalTateHomFrobenius A B p.val hp,
      Module.finrank_baseChange, (homAbelianSchemeEquiv A B).finrank_eq]
    exact finrank_rationalTateHomFrobenius_le_of_split X Y p.val hp hs
  refine ⟨LinearEquiv.ofBijective (tateComparison A B ℓ)
    (tateComparison_bijective_of_finrank_le A B ℓ hℓ hfin), fun f => ?_⟩
  change tateHomComparison A B ℓ (1 ⊗ₜ[ℤ] f) = _
  rw [tateHomComparison_tmul, one_smul]

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.finite_end0_field
#print axioms Langlands.AbelianVariety.tateComparison
#print axioms Langlands.AbelianVariety.surjective_of_torsionFree_quotient_of_finrank_le
#print axioms Langlands.AbelianVariety.tateComparison_bijective_of_finrank_le
#print axioms Langlands.AbelianVariety.tateTheorem
