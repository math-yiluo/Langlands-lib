import Langlands.Representation.RealReductive.CompactCartanLowestVermaWeights
import Langlands.Representation.RealReductive.CompactKTypeCartanWeight
import Langlands.Representation.RealReductive.CompactCartanShiftedFourier
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.CompactFiniteTensorRepresentation
import Langlands.Representation.Classification.FiniteIndexSocle
import Langlands.Representation.SubrepresentationLattice

/-! # Weight bases for finite compact modules at a compact Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Module
open Langlands.Representation (HasContinuousFiniteOrbits)
open private iSup_atoms_eq_top_of_semisimple from
  Langlands.Representation.Classification.FiniteIndexSocle

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ R.maximalCompact V} {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The restriction of a compact representation to the compact Cartan subgroup. -/
def cartanRestriction (σ : Representation ℂ R.maximalCompact V) :
    Representation ℂ (R.compactCartanSubgroup 𝔱) V :=
  σ.comp (R.compactCartanToMaximalCompact h𝔱)

theorem IsKTypeDifferential.weight_of_invariant_line (hd : R.IsKTypeDifferential σ d)
    {x : V} (hx : x ≠ 0) (hline : ∀ b, ∃ c : ℂ, c • x = cartanRestriction h𝔱 σ b x) :
    ∃ χ : 𝔱 →ₗ[ℝ] ℂ, x ∈ R.compactCartanKWeightSpace h𝔱 d χ := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let t := R.complexCartanInK h𝔱
  let μ : t →ₗ[ℂ] ℂ := ℓ.comp ((LinearMap.applyₗ x).comp (d.toLinearMap.comp t.incl.toLinearMap))
  let χ := (R.compactWeightEquiv h𝔱).symm μ
  refine ⟨χ, (R.mem_compactCartanKWeightSpace h𝔱).mpr ?_⟩
  intro X
  let Y : R.kAlgebra := R.complexCartanInKEquiv h𝔱 (R.complexCartanOne X)
  have he : χ X = ℓ (d Y x) := by
    rw [← R.complexCartanForm_one χ, ← R.compactWeightEquiv_apply h𝔱]
    unfold χ
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let γ := R.maximalCompactOneParameter (h𝔱.2 X.property)
  have hγ : R.IsPairTangent γ Y := R.isPairTangent_maximalCompactOneParameter (h𝔱.2 X.property)
  have hscalar (r : ℝ) : σ (γ r) x = ℓ (σ (γ r) x) • x := by
    let b : R.compactCartanSubgroup 𝔱 :=
      ⟨R.exp (r • (X : R.lieAlgebra)), (compactCartanCharacterData R 𝔱 h𝔱).1 (r • X)⟩
    obtain ⟨c, hc⟩ := hline b
    change c • x = σ (γ r) x at hc
    rw [← hc, map_smul, hℓ, smul_eq_mul, mul_one]
  rw [he, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  have hder := (hd.2 γ Y hγ x ℓ).mul_const (f x)
  have hfun : (fun r => ℓ (σ (γ r) x) * f x) = fun r => f (σ (γ r) x) := by
    funext r
    exact (map_smul f (ℓ (σ (γ r) x)) x).symm.trans (congrArg f (hscalar r).symm)
  rw [hfun] at hder
  rw [map_sub, map_smul, smul_eq_mul]
  exact sub_eq_zero.mpr ((hd.2 γ Y hγ x f).unique hder)

variable [ConnectedSpace G] [FiniteDimensional ℂ V]

theorem IsKTypeDifferential.iSup_cartan_weightSpace (hd : R.IsKTypeDifferential σ d) :
    (⨆ χ, R.compactCartanKWeightSpace h𝔱 d χ) = ⊤ := by
  let τ := cartanRestriction h𝔱 σ
  let : CompactSpace (R.compactCartanSubgroup 𝔱) := R.compactSpace_compactCartanSubgroup h𝔱
  let : IsMulCommutative (R.compactCartanSubgroup 𝔱) := ⟨⟨compactCartan_mul_comm h𝔱⟩⟩
  have ht : HasContinuousFiniteOrbits τ :=
    ⟨fun x => by unfold Langlands.FiniteVectors.IsFiniteVector; infer_instance,
      fun x f => (hd.1 x f).comp (continuous_compactCartanToMaximalCompact h𝔱)⟩
  have hsup := iSup_atoms_eq_top_of_semisimple τ ht.isSemisimple
  have he : (⨆ S : {S : Subrepresentation τ // IsAtom S}, S.val.toSubmodule) = ⊤ := by
    rw [← Langlands.Subrepresentation.toSubmodule_iSup, hsup]
    rfl
  apply top_unique
  rw [← he]
  refine iSup_le fun S x hx => ?_
  by_cases hx₀ : x = 0
  · rw [hx₀]
    exact Submodule.zero_mem _
  have : S.val.toRepresentation.IsIrreducible :=
    Langlands.FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom S.val S.property
  have hdim := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative S.val.toRepresentation
  have hline (g : R.compactCartanSubgroup 𝔱) : ∃ c : ℂ, c • x = τ g x := by
    let z : S.val.toSubmodule := ⟨x, hx⟩
    have hz : z ≠ 0 := fun h => hx₀ (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hdim (S.val.toRepresentation g z)
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨χ, hχ⟩ := hd.weight_of_invariant_line h𝔱 hx₀ hline
  exact Submodule.mem_iSup_of_mem χ hχ

theorem IsKTypeDifferential.exists_cartan_weightBasis (hd : R.IsKTypeDifferential σ d) :
    ∃ (J : Type w) (_ : Fintype J) (b : Basis J ℂ V) (β : J → 𝔱 →ₗ[ℝ] ℂ),
      ∀ j, b j ∈ R.compactCartanKWeightSpace h𝔱 d (β j) := by
  classical
  let S : Set V := {x | ∃ χ, x ∈ R.compactCartanKWeightSpace h𝔱 d χ}
  have hS : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    rw [← hd.iSup_cartan_weightSpace h𝔱]
    exact iSup_le fun χ x hx => Submodule.subset_span (show x ∈ S from ⟨χ, hx⟩)
  obtain ⟨T, hT, hspanT, hli⟩ := exists_linearIndependent ℂ S
  let : Finite T := hli.finite
  let b := Basis.mk hli (by rw [Subtype.range_coe, hspanT, hS])
  have hb (j : T) : ∃ χ, b j ∈ R.compactCartanKWeightSpace h𝔱 d χ := by
    change b j ∈ S
    simpa [b] using hT j.property
  choose β hβ using hb
  exact ⟨T, Fintype.ofFinite T, b, β, hβ⟩

end Langlands.RealReductive.RealReductiveGroup
