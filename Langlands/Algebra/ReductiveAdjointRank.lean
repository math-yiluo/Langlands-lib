import Langlands.Algebra.ReductiveCenterDerived

/-!
# Adjoint nilpotence and rank in the center–derived decomposition

The adjoint action factors through the derived component in a Lie
algebra whose central quotient has nondegenerate Killing form.
-/

noncomputable section

open Function LieAlgebra Module

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)]

local notation "Z" => LieAlgebra.center K L
local notation "D" => LieAlgebra.derivedSeries K L 1
local notation "eCD" => centerProdDerivedEquiv (K := K) (L := L)

/-- Projection onto the derived component in the center–derived
decomposition, valued in the derived ideal. -/
def derivedPart : L →ₗ⁅K⁆ D :=
  (LieHom.snd K Z D).comp (eCD).symm.toLieHom

@[simp]
theorem derivedPart_centerProdDerivedEquiv (z : Z) (x : D) :
    derivedPart (K := K) (eCD (z, x)) = x := by
  change ((eCD).symm (eCD (z, x))).2 = x
  rw [LieEquiv.symm_apply_apply]

@[simp]
theorem derivedPart_coe (x : D) : derivedPart (K := K) (x : L) = x := by
  simpa only [centerProdDerivedEquiv_apply, LieSubmodule.coe_zero, zero_add] using
    (derivedPart_centerProdDerivedEquiv (K := K) (0 : Z) x)

theorem derivedPart_surjective : Surjective (derivedPart (K := K) (L := L)) :=
  fun x => ⟨x, derivedPart_coe x⟩

theorem coe_derivedPart (x : L) :
    ((derivedPart (K := K) x : D) : L) = casimirDerivedProjection (K := K) x := by
  obtain ⟨⟨z, y⟩, rfl⟩ := (eCD).surjective x
  change ((derivedPart (K := K) (eCD (z, y)) : D) : L) =
    casimirDerivedProjection (K := K) (eCD (z, y))
  rw [derivedPart_centerProdDerivedEquiv, centerProdDerivedEquiv_apply, map_add,
    casimirDerivedProjection_eq_zero_of_mem_center z.2,
    casimirDerivedProjection_eq_self_of_mem_derived y.2, zero_add]

/-- The adjoint endomorphism is the adjoint endomorphism of its derived
part, composed with projection and inclusion. -/
theorem ad_eq_comp_derivedPart (x : L) :
    LieAlgebra.ad K L x =
      ((D).incl.toLinearMap.comp (LieAlgebra.ad K D (derivedPart x))).comp
        (derivedPart (K := K)).toLinearMap := by
  apply LinearMap.ext
  intro y
  obtain ⟨⟨z, u⟩, rfl⟩ := (eCD).surjective x
  obtain ⟨⟨w, v⟩, rfl⟩ := (eCD).surjective y
  change ⁅eCD (z, u), eCD (w, v)⁆ =
    (⁅derivedPart (K := K) (eCD (z, u)), derivedPart (K := K) (eCD (w, v))⁆ : D)
  rw [derivedPart_centerProdDerivedEquiv, derivedPart_centerProdDerivedEquiv, ← (eCD).map_lie]
  have hzw : ⁅z, w⁆ = 0 := Subtype.ext (w.2 z)
  change eCD (⁅z, w⁆, ⁅u, v⁆) = _
  rw [hzw, centerProdDerivedEquiv_apply, LieSubmodule.coe_zero, zero_add]

private theorem ad_pow_succ_eq_comp_derivedPart (x : L) (n : ℕ) :
    LieAlgebra.ad K L x ^ (n + 1) =
      ((D).incl.toLinearMap.comp (LieAlgebra.ad K D (derivedPart x) ^ (n + 1))).comp
        (derivedPart (K := K)).toLinearMap := by
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using ad_eq_comp_derivedPart x
  | succ n ih =>
    rw [pow_succ (LieAlgebra.ad K L x), ih, ad_eq_comp_derivedPart x,
      pow_succ (LieAlgebra.ad K D (derivedPart x))]
    apply LinearMap.ext
    intro y
    let T := LieAlgebra.ad K D (derivedPart x)
    let p : L →ₗ⁅K⁆ D := derivedPart
    change (↑((T ^ (n + 1)) (p ((T (p y) : D) : L))) : L) =
      ((T ^ (n + 1)) (T (p y)) : D)
    rw [derivedPart_coe]

theorem isNilpotent_ad_iff_derivedPart (x : L) :
    IsNilpotent (LieAlgebra.ad K L x) ↔ IsNilpotent (LieAlgebra.ad K D (derivedPart x)) := by
  let T := LieAlgebra.ad K D (derivedPart x)
  let U := LieAlgebra.ad K L x
  constructor
  · rintro ⟨n, hn⟩
    have hn' : U ^ (n + 1) = 0 := by rw [pow_succ, show U ^ n = 0 from hn, zero_mul]
    have h := ad_pow_succ_eq_comp_derivedPart (K := K) x n
    rw [show LieAlgebra.ad K L x ^ (n + 1) = 0 from hn'] at h
    refine ⟨n + 1, LinearMap.ext fun v => ?_⟩
    have he := LinearMap.congr_fun h (v : L)
    change 0 = (↑((T ^ (n + 1)) (derivedPart (K := K) (v : L))) : L) at he
    rw [derivedPart_coe] at he
    exact Subtype.ext he.symm
  · rintro ⟨n, hn⟩
    have hn' : T ^ (n + 1) = 0 := by rw [pow_succ, show T ^ n = 0 from hn, zero_mul]
    refine ⟨n + 1, ?_⟩
    rw [ad_pow_succ_eq_comp_derivedPart, show LieAlgebra.ad K D (derivedPart x) ^ (n + 1) = 0
      from hn', LinearMap.comp_zero, LinearMap.zero_comp]

theorem finrank_range_ad_eq_derivedPart (x : L) :
    finrank K (LieAlgebra.ad K L x).range =
      finrank K (LieAlgebra.ad K D (derivedPart x)).range := by
  rw [ad_eq_comp_derivedPart, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (derivedPart_surjective (K := K) (L := L))),
    LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (D).incl.toLinearMap (D).incl_injective _).symm.finrank_eq

theorem casimirDerivedProjection_apply_lieEquiv (e : L ≃ₗ⁅K⁆ L) (x : L) :
    casimirDerivedProjection (K := K) (e x) = e (casimirDerivedProjection (K := K) x) := by
  let C := casimirDerivedProjection (K := K) (L := L)
  have hZ : x - C x ∈ Z :=
    (centerQuotientLieHom_eq_zero_iff _).mp (by
      rw [map_sub, centerQuotientLieHom_casimirDerivedProjection, sub_self])
  have heZ : e (x - C x) ∈ Z := by
    change ∀ y : L, ⁅y, e (x - C x)⁆ = 0
    intro y
    obtain ⟨y, rfl⟩ := e.surjective y
    change ⁅e y, e (x - C x)⁆ = 0
    rw [← e.map_lie, show ⁅y, x - C x⁆ = 0 from hZ y, map_zero]
  have heD : e (C x) ∈ D := by
    have hmap := LieIdeal.derivedSeries_map_eq (f := e.toLieHom) 1 e.surjective
    rw [← hmap]
    exact LieIdeal.mem_map (f := e.toLieHom) (casimirDerivedProjection_mem_derived (K := K) x)
  calc
    C (e x) = C (e (x - C x) + e (C x)) := by rw [← map_add, sub_add_cancel]
    _ = e (C x) := by
      rw [map_add, casimirDerivedProjection_eq_zero_of_mem_center heZ,
        casimirDerivedProjection_eq_self_of_mem_derived heD, zero_add]

end Langlands.Algebra
