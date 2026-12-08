import Langlands.Representation.Archimedean.GKConstituentExactSequence
import Langlands.Representation.Archimedean.RealStandardConstituentPermutation
import Langlands.Representation.Archimedean.ComplexStandardConstituent

/-! # Permutations of irreducible constituents of standard modules -/

set_option autoImplicit false

namespace Langlands.Archimedean

open ConstituentCompression Langlands.LocalFactor.Archimedean
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Complexification

variable {F : Type} [RCLike F] {n : ℕ} {M J : Type*}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup J] [Module ℂ J]

local notation "K" => Matrix.unitaryGroup (Fin n) F
local notation "𝔤" => Matrix (Fin n) (Fin n) F
local notation "𝔤ℂ" => ℂ ⊗[ℝ] 𝔤

private theorem stable_of_one_tmul (π : 𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (W : Submodule ℂ M)
    (h : ∀ X : 𝔤, ∀ x ∈ W, π (1 ⊗ₜ X) x ∈ W) :
    ∀ (X : 𝔤ℂ) (x : M), x ∈ W → π X x ∈ W := by
  intro X x hx
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    have he : (c ⊗ₜ[ℝ] X : 𝔤ℂ) = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, LinearMap.smul_apply]
    exact W.smul_mem c (h X x hx)
  | add X Y hX hY =>
    rw [map_add π, LinearMap.add_apply]
    exact W.add_mem hX hY

private theorem isGKConstituent_iff_real_directions
    (ρ : Representation ℂ K M) (π : 𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ M)
    (σ : Representation ℂ K J) (τ : 𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ J) :
    IsGKConstituent ρ π σ τ ↔
      IsOperatorConstituent
        (Sum.elim (fun k => ρ k) (fun X : 𝔤 => π (1 ⊗ₜ X)))
        (Sum.elim (fun k => σ k) (fun X : 𝔤 => τ (1 ⊗ₜ X))) := by
  constructor
  · intro h
    obtain ⟨W, hW, p, hp⟩ := isOperatorConstituent_iff_exists_isGKSubquotientMap.mp h
    refine ⟨W, ?_, p, hp.1, ?_⟩
    · rintro (k | X)
      · exact hW.1 k
      · exact hW.2 (1 ⊗ₜ X)
    · rintro (k | X)
      · exact hp.2.1 k
      · exact hp.2.2 (1 ⊗ₜ X)
  · rintro ⟨W, hW, p, hp, hop⟩
    have h : IsGKSubmodule ρ π W :=
      ⟨fun k => hW (.inl k), stable_of_one_tmul π W (fun X => hW (.inr X))⟩
    refine isOperatorConstituent_iff_exists_isGKSubquotientMap.mpr
      ⟨W, h, p, hp, (fun k => hop (.inl k)), ?_⟩
    intro X x
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      have he : (c ⊗ₜ[ℝ] X : 𝔤ℂ) = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hsmul : (⟨π (c ⊗ₜ X) x, h.2 _ x x.2⟩ : W) =
          c • (⟨π (1 ⊗ₜ X) x, h.2 _ x x.2⟩ : W) := by
        apply Subtype.ext
        change π (c ⊗ₜ X) x = c • π (1 ⊗ₜ X) x
        rw [he, map_smul, LinearMap.smul_apply]
      have hopX : p ⟨π (1 ⊗ₜ X) x, h.2 _ x x.2⟩ = τ (1 ⊗ₜ X) (p x) :=
        hop (.inr X) x
      rw [hsmul, map_smul, hopX, he, map_smul, LinearMap.smul_apply]
    | add X Y hX hY =>
      have hadd : (⟨π (X + Y) x, h.2 _ x x.2⟩ : W) =
          (⟨π X x, h.2 X x x.2⟩ : W) + (⟨π Y x, h.2 Y x x.2⟩ : W) := by
        apply Subtype.ext
        change π (X + Y) x = π X x + π Y x
        rw [map_add π, LinearMap.add_apply]
      rw [hadd, map_add, hX, hY, map_add, LinearMap.add_apply]

private theorem irreducible_of_real_directions
    {σ : Representation ℂ K J} {τ : 𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ J}
    (h : IsIrreducibleGKModule σ τ)
    (W : Submodule ℂ J) (hK : ∀ (k : K) (x : J), x ∈ W → σ k x ∈ W)
    (hL : ∀ X : 𝔤, ∀ x ∈ W, τ (1 ⊗ₜ X) x ∈ W) : W = ⊥ ∨ W = ⊤ :=
  h.2 W hK (stable_of_one_tmul τ W hL)

end Complexification

/-- Permuting real inducing blocks preserves irreducible constituents for the
compact and complexified Lie actions. -/
theorem realStandardGKConstituent_perm {n : ℕ} {ds es : List RealBlock}
    {J : Type*} [AddCommGroup J] [Module ℂ J]
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) J}
    {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ J}
    (hirr : IsIrreducibleGKModule σ τ) (hperm : ds.Perm es) (hr : realRank ds = n)
    (h : IsGKConstituent (realStandardRep n ds) (realStandardLie n ds) σ τ) :
    IsGKConstituent (realStandardRep n es) (realStandardLie n es) σ τ := by
  let : Nontrivial J := hirr.1
  refine (isGKConstituent_iff_real_directions (realStandardRep n es)
    (realStandardLie n es) σ τ).mpr ?_
  exact realStandardConstituent_perm σ (fun X => τ (1 ⊗ₜ X)) hperm hr
    (irreducible_of_real_directions hirr)
    ((isGKConstituent_iff_real_directions (realStandardRep n ds)
      (realStandardLie n ds) σ τ).mp h)

/-- Permuting complex inducing characters preserves irreducible constituents for the
compact and complexified Lie actions. -/
theorem complexStandardGKConstituent_perm {n : ℕ} {ds es : List ComplexCharacterData}
    {J : Type*} [AddCommGroup J] [Module ℂ J]
    {σ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) J}
    {τ : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ J}
    (hirr : IsIrreducibleGKModule σ τ) (hperm : ds.Perm es) (hr : ds.length = n)
    (h : IsGKConstituent (complexStandardRep n ds) (complexStandardLie n ds) σ τ) :
    IsGKConstituent (complexStandardRep n es) (complexStandardLie n es) σ τ := by
  let : Nontrivial J := hirr.1
  refine (isGKConstituent_iff_real_directions (complexStandardRep n es)
    (complexStandardLie n es) σ τ).mpr ?_
  exact complexStandardConstituent_of_perm σ (fun X => τ (1 ⊗ₜ X))
    (irreducible_of_real_directions hirr) hr hperm
    ((isGKConstituent_iff_real_directions (complexStandardRep n ds)
      (complexStandardLie n ds) σ τ).mp h)

end Langlands.Archimedean
