import Langlands.Endoscopy.SimultaneousTransfer.Stable

/-! # Test functions compactly supported modulo the central torus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, p. 34, define
`C^∞_{c,λ_1}(G̃'_1(F))` as the smooth functions `f_1` on the auxiliary space with
`f_1(c_1 δ_1) = λ_1(c_1)⁻¹ f_1(δ_1)` for `c_1 ∈ C_1(F)` that are compactly supported modulo
`C_1(F)`. Arthur, *The endoscopic classification of representations*, §3.1, p. 123, defines the
equivariant Hecke algebra `H(G, χ)` by the same two conditions relative to a central subgroup
`X_G` and applies it to the auxiliary group in §3.2, p. 133. This module defines the space in the
rational charts of `Langlands.Endoscopy.SimultaneousTransfer.Auxiliary`, where a point `p` of
`J(F)` stands for `p` times the upstairs origin, and smooth means locally constant.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped PointInstances

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine J.X.left] {θ : H ≅ H} {φ : J ≅ J}

/-- The locally constant functions `f` on the auxiliary chart `J(F)` with
`f(c p) = χ(c)⁻¹ f(p)` for `c` in the central torus `C(F)`, whose support lies in `C(F) K` for a
compact set `K ⊆ J(F)`. -/
def moduloCenterTestSpace (E : Auxiliary θ φ) (χ : rationalPoints E.C.toGrp →* ℂˣ) :
    Submodule ℂ (rationalPoints J → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    (∀ c p, f (E.includeCenter c * p) = ((χ c)⁻¹ : ℂˣ).val * f p) ∧
    ∃ K : Set (rationalPoints J), IsCompact K ∧
      ∀ p, f p ≠ 0 → ∃ c, E.includeCenter c * p ∈ K}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, cf, K, hK, sf⟩ ⟨hg, cg, L, hL, sg⟩
    refine ⟨hf.comp₂ hg (· + ·), ?_, K ∪ L, hK.union hL, ?_⟩
    · intro c p
      simp only [Pi.add_apply, cf, cg, mul_add]
    · intro p hp
      by_cases h : f p = 0
      · obtain ⟨c, hc⟩ := sg p (by simpa [h] using hp)
        exact ⟨c, Or.inr hc⟩
      · obtain ⟨c, hc⟩ := sf p h
        exact ⟨c, Or.inl hc⟩
  smul_mem' := by
    rintro a f ⟨hf, cf, K, hK, sf⟩
    refine ⟨hf.comp (a • ·), ?_, K, hK, ?_⟩
    · intro c p
      simp only [Pi.smul_apply, cf, smul_eq_mul, mul_left_comm a]
    · intro p hp
      exact sf p (fun h => hp (by simp [h]))

end Langlands.Stabilization.Conventions
