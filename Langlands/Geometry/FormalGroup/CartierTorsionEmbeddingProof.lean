import Langlands.Geometry.FormalGroup.CartierTorsionEmbedding
import Mathlib.LinearAlgebra.BilinearMap

/-! # A cyclic decomposition bound for the torsion dual -/

set_option autoImplicit false

namespace Langlands.DieudonneCovectors.CartierDual

open Submodule LinearMap

universe u

variable {R : Type u} [CommRing R] [IsDomain R]

private abbrev Values (R : Type u) [CommRing R] [IsDomain R] :=
  FractionRing R ⧸ LinearMap.range (Algebra.linearMap R (FractionRing R))

private theorem cyclic (d : R) (hd : d ≠ 0) :
    ∃ f : (R ⧸ R ∙ d) →ₗ[R] (R ⧸ R ∙ d) →ₗ[R] Values R, Function.Injective f := by
  let a := algebraMap R (FractionRing R)
  have ha : Function.Injective a := IsFractionRing.injective R (FractionRing R)
  have h : a d ≠ 0 := (map_ne_zero_iff a ha).mpr hd
  let v : Values R := Submodule.Quotient.mk ((a d)⁻¹)
  have hv (r : R) : r • v = 0 ↔ r ∈ R ∙ d := by
    change Submodule.Quotient.mk (p := LinearMap.range (Algebra.linearMap R (FractionRing R)))
      (r • (a d)⁻¹) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, mem_span_singleton,
      Algebra.smul_def, ← div_eq_mul_inv]
    change (∃ x : R, a x = a r / a d) ↔ ∃ x : R, x * d = r
    simp only [eq_div_iff h, ← map_mul, ha.eq_iff]
  have hz := (hv d).mpr (mem_span_singleton_self d)
  let g : (R ⧸ R ∙ d) →ₗ[R] Values R := liftQSpanSingleton d (toSpanSingleton R _ v) hz
  have hg : d • g = 0 := by
    apply LinearMap.ext
    rintro ⟨x⟩
    change d • (x • v) = 0
    rw [smul_comm, hz, smul_zero]
  refine ⟨liftQSpanSingleton d (toSpanSingleton R _ g) hg, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨r⟩ hr
  have hr' := DFunLike.congr_fun hr (Submodule.Quotient.mk (1 : R))
  change r • ((1 : R) • v) = 0 at hr'
  rw [one_smul] at hr'
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((hv r).mp hr')

/-- Use a separate denominator for each cyclic summand. -/
theorem torsionEmbedding (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    TorsionEmbeddingStatement R := by
  classical
  intro M _ _ _ ht
  obtain ⟨ι, _, p, hp, n, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  let A := fun i : ι => R ⧸ R ∙ p i ^ n i
  let E : M ≃ₗ[R] (∀ i, A i) := e.trans (DirectSum.linearEquivFunOnFintype R ι A)
  choose f hf using fun i => cyclic (p i ^ n i) (pow_ne_zero _ (hp i).ne_zero)
  let c : ∀ i, M →ₗ[R] A i := fun i => (LinearMap.proj i).comp E.toLinearMap
  let B : M →ₗ[R] M →ₗ[R] Values R := ∑ i, ((f i).comp (c i)).compl₂ (c i)
  have ev (x y : M) : B x y = ∑ i, f i (E x i) (E y i) := by
    simp [B, c, LinearMap.sum_apply]
  refine ⟨B, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply E.injective
  rw [map_zero]
  funext i
  apply hf i
  change f i (E x i) = f i 0
  rw [map_zero]
  apply LinearMap.ext
  intro y
  have he := ev x (E.symm (Pi.single i y))
  rw [hx, E.apply_symm_apply, Finset.sum_eq_single i] at he
  · simpa using he.symm
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

end Langlands.DieudonneCovectors.CartierDual
