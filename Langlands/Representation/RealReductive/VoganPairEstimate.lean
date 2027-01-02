import Langlands.Representation.RealReductive.VoganCompactPairForm
import Langlands.Representation.RealReductive.VoganCompactSymmetric
import Langlands.Representation.RealReductive.VoganCompactEstimate
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

/-! # A compact type estimate for arbitrary pair modules -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Archimedean HarishChandraPair RealReductiveGroup Zuckerman
open Langlands.Algebra.HarishChandra
open scoped _root_.InnerProductSpace ComplexConjugate
open private conj_tangent from Langlands.Representation.RealReductive.ZuckermanHaarForm
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

section Skew
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  (h : R.harishChandraPair.IsGKModule ρ π)
  (hu : ∀ g x y, ⟪ρ g x,ρ g y⟫_ℂ = ⟪x,y⟫_ℂ)
include h hu

private theorem tangent_skew (γ : ℝ → R.maximalCompact) (X : R.kAlgebra)
    (ht : R.IsPairTangent γ X.val) (x y : V) :
    ⟪x,π X.val y⟫_ℂ = -⟪π X.val x,y⟫_ℂ := by
  have h₁ := h.2.2.1 γ X.val ht y (innerₛₗ ℂ x)
  have h₂ := h.2.2.1 (fun t => (γ t)⁻¹) (-X.val) (R.isPairTangent_inv ht) x (innerₛₗ ℂ y)
  have h₃ := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h₂
  have he (g : R.maximalCompact) : ⟪ρ g⁻¹ x,y⟫_ℂ = ⟪x,ρ g y⟫_ℂ := by
    rw [← hu g (ρ g⁻¹ x) y,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
      Module.End.one_apply]
  simp only [Function.comp_def,Complex.conjCLE_apply,innerₛₗ_apply_apply,inner_conj_symm,
    he,map_neg,LinearMap.neg_apply] at h₃
  exact (h₁.unique h₃).trans (congrArg Neg.neg (inner_conj_symm _ _))

/-- The compact conjugation makes the restricted action unitary whenever
    the maximal compact group preserves the given inner product. -/
def pairUnitaryForm (h : R.harishChandraPair.IsGKModule ρ π)
    (hu : ∀ g x y, ⟪ρ g x,ρ g y⟫_ℂ = ⟪x,y⟫_ℂ) :
    UnitaryForm (π.comp R.kAlgebra.incl) where
  bar := compactConj R
  involutive := compactConj_involutive
  bracket := compactConj_bracket
  inner_action X x y := by
    let τ := π.comp R.kAlgebra.incl
    let S : Submodule ℂ R.kAlgebra := {
      carrier := {Y | ⟪x,τ Y y⟫_ℂ = -⟪τ (compactConj R Y) x,y⟫_ℂ}
      zero_mem' := by simp
      add_mem' := by
        intro Y Z hY hZ
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply,inner_add_left,
          inner_add_right] at hY hZ ⊢
        rw [hY,hZ,neg_add]
      smul_mem' := by
        intro c Y hY
        simp only [Set.mem_ofPred_eq, map_smul, map_smulₛₗ, LinearMap.smul_apply,
          inner_smul_left,inner_smul_right,Complex.conj_conj] at hY ⊢
        rw [hY,mul_neg] }
    apply mem_of_forall_isPairTangent (R := R) (S := S) _ X
    intro γ Y ht
    have hy : compactConj R Y = Y := Subtype.ext (conj_tangent ht)
    change ⟪x,τ Y y⟫_ℂ = -⟪τ (compactConj R Y) x,y⟫_ℂ
    rw [hy]
    exact tangent_skew h hu γ Y ht x y
end Skew

theorem exists_compactType_of_character (X : ModuleRep.{v,u,w} R.harishChandraPair)
    (hn : Nontrivial X.Space) {H : LieSubalgebra ℂ R.complexLieAlgebra}
    {ν : Module.Dual ℂ H} {ψ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hH : IsSplitCartan H) (hν : IsHarishChandraParameter H ν ψ) (him : ImaginaryOnDerived ν)
    (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ) :
    ∃ μ : VoganCompactType.{u,v,0} R, μ.MeetsGradingBound.{k,r} ∧ μ.OccursIn X := by
  obtain ⟨b⟩ := compact_isUnitarizable X
  let _ : InnerProductSpace.Core ℂ X.Space := b.toInnerProductCore
  let _ : NormedAddCommGroup X.Space := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ X.Space :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ X.Space)
  obtain ⟨F⟩ := nonempty_compactFlag R
  obtain ⟨S⟩ := F.exists_symmetricWeightBasis
  let _ := R.hasCentralRadical_complexLieAlgebra
  obtain ⟨D,hD,hst,hb⟩ := SymmetricWeightBasis.exists_gradingBound.{k,r} (S := S)
    (pairUnitaryForm X.isGKModule b.invariant) R.kAlgebra.toSubmodule.injective_subtype
    F.regular F.bar_mem F.anti (compact_locallyFinite R.harishChandraPair_isCompatible X.isGKModule)
    hH hν him (fun z v => by rw [hX z,Module.algebraMap_end_apply]; rfl)
  exact exists_compactType_of_gradingBound X hD hst hb

end Langlands.RealReductive.VoganLieResolution
