import Langlands.Stabilization.Coefficient.ArthurDeterminant
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof
import Langlands.Stabilization.Coefficient.KappaProof
import Langlands.Stabilization.Coefficient.DeterminantProof
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! # The lifting index in Arthur's determinant formula -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Endoscopy.LocalDuality

universe u

private theorem mem_neutral_iff {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (z : G) :
    e z ∈ Subgroup.connectedComponentOfOne H ↔ z ∈ Subgroup.connectedComponentOfOne G := by
  change e z ∈ connectedComponent (1 : H) ↔ z ∈ connectedComponent (1 : G)
  constructor
  · intro hz
    simpa only [map_one, e.symm_apply_apply] using
      (map_continuous e.symm).mapsTo_connectedComponent 1 hz
  · intro hz
    simpa only [map_one] using (map_continuous e).mapsTo_connectedComponent 1 hz

private theorem restriction_kernel {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup X] {θ : X ≃ₗ[ℤ] X}
    (e : G ≃ₜ* Kappa θ) (c : Components (twistPowers θ) ≃* (kappaRestriction θ).range)
    (hc : ∀ t : Kappa θ, (c (component (twistPowers θ) t)).val = kappaRestriction θ t) :
    ((kappaRestriction θ).comp e.toMonoidHom).ker = Subgroup.connectedComponentOfOne G := by
  apply Subgroup.ext
  intro z
  change kappaRestriction θ (e z) = 1 ↔ _
  rw [← hc]
  exact (show (c (component (twistPowers θ) (e z))).val = 1 ↔
      c (component (twistPowers θ) (e z)) = 1 from
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩).trans
    (c.map_eq_one_iff.trans ((QuotientGroup.eq_one_iff (e z)).trans (mem_neutral_iff e z)))

private theorem moving_eq_top_of_injective {X : Type*} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {θ : X ≃ₗ[ℤ] X}
    (hsat : ∀ x, x ∈ movingLattice θ ↔
      ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ LinearMap.range (θ.toLinearMap - 1))
    (hinj : Function.Injective (θ.toLinearMap - 1 : X →ₗ[ℤ] X)) : movingLattice θ = ⊤ := by
  let N := LinearMap.range (θ.toLinearMap - 1)
  have : Finite (X ⧸ N) :=
    N.finiteQuotientOfFreeOfRankEq (LinearMap.finrank_range_of_inj hinj)
  apply Submodule.eq_top_iff'.mpr
  intro x
  refine (hsat x).mpr ⟨Nat.card (X ⧸ N), Int.ofNat_ne_zero.mpr Nat.card_pos.ne', ?_⟩
  simpa using! N.toAddSubgroup.nsmul_index_mem x

private theorem comparison_of_coordinates {G X : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {θ : X ≃ₗ[ℤ] X} (e : G ≃ₜ* Kappa θ)
    (horder : componentOrder G = Nat.card (Components (twistPowers θ)))
    (hpos : 0 < componentOrder G)
    (hsem : let d := θ.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0) :
    let d := θ.toLinearMap - 1
    let r := kappaRestriction θ
    (r.comp e.toMonoidHom).ker = Subgroup.connectedComponentOfOne G ∧
    0 < r.range.index ∧ 0 < quotientDet ℚ θ ∧
    quotientDet ℚ θ = (componentOrder G : ℚ) * r.range.index ∧
    (quotientDet ℚ θ : ℝ) = quotientDet ℝ θ ∧
    (quotientDet ℚ θ = componentOrder G ↔ Function.Surjective r) ∧
    ((θ = 1 ∨ Function.Injective d ∨ LinearMap.ker d ⊔ movingLattice θ = ⊤) →
      Function.Surjective r ∧ (∃ f : G →* torusFixed (movingTwist θ), Function.Surjective f ∧
        f.ker = Subgroup.connectedComponentOfOne G) ∧
      (componentOrder G : ℝ) = quotientDet ℝ θ) := by
  let r := kappaRestriction θ
  obtain ⟨hsat, hfin, _, ⟨c, hc⟩, hcount, hsplit⟩ := kappaFacts θ hsem
  obtain ⟨_, hcast, hmov, hj⟩ := determinantFacts.1 θ hsem
  have hker := restriction_kernel e c hc
  have hindex : 0 < r.range.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hformula : quotientDet ℚ θ = (componentOrder G : ℚ) * r.range.index := by
    apply Rat.cast_injective (α := ℝ)
    rw [hcast, hmov, horder, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
    exact hcount.symm
  have hiff : quotientDet ℚ θ = componentOrder G ↔ Function.Surjective r := by
    have hn : (componentOrder G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [hformula, mul_eq_left₀ hn, Nat.cast_eq_one, Subgroup.index_eq_one,
      MonoidHom.range_eq_top]
  refine ⟨hker, hindex, hj, hformula, hcast, hiff, ?_⟩
  intro h
  have hsurj : Function.Surjective r := by
    apply hsplit
    rcases h with hid | hinj | hsum
    · rw [hid, show (1 : X ≃ₗ[ℤ] X).toLinearMap = 1 from rfl,
        sub_self, LinearMap.ker_zero, top_sup_eq]
    · rw [moving_eq_top_of_injective hsat hinj, sup_top_eq]
    · exact hsum
  refine ⟨hsurj, ⟨r.comp e.toMonoidHom, hsurj.comp e.surjective, hker⟩, ?_⟩
  exact (show (quotientDet ℚ θ : ℝ) = (componentOrder G : ℝ) by
    rw [hiff.mpr hsurj, Rat.cast_natCast]).symm.trans hcast

private theorem free_mod_torsion (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    Module.Free ℤ (M ⧸ Submodule.torsion ℤ M) ∧
      Module.Finite ℤ (M ⧸ Submodule.torsion ℤ M) := ⟨inferInstance, inferInstance⟩

/-- The order of the matrix component group, including the exact index of liftable
fixed characters, and the integral cases of Arthur's formula (3.2.5). -/
theorem arthurDeterminant : ArthurDeterminantStatement.{u} := by
  intro W _ _ F _ _ L a D A
  have facts := @free_mod_torsion (Representation.Coinvariants A.G.ρ) _
    (Representation.Coinvariants.instFinite A.G.ρ)
  have h := (fixedCoordinates A).2.2
  have horder := h.2.2.2.1
  have hpos := h.2.2.2.2.2.2
  refine h.1.elim fun e he => ?_
  have hcmp := @comparison_of_coordinates (kappaG L) A.G.splitLattice _ _ _ _ facts.1 facts.2
    A.θ e horder hpos A.semisimple
  exact ⟨⟨e, he, hcmp.1⟩, hcmp.2⟩

end Langlands.Stabilization.Coefficient
