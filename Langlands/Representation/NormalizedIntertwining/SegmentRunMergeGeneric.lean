import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeFactor
import Langlands.Representation.NormalizedIntertwining.SegmentRunMoveGeneric
import Langlands.Representation.NormalizedIntertwining.EmbeddedImageFactorization

/-!
# The merge move for abstract refined data

Two block-diagonal reversals on a common source datum, related by a permutation `ρ` of the
target of the first one, give a move on the items invariant: the numerators of the presentation
of `N(y, π₀)` with values in the image of the first reversal give the same for `N(τ y, π₀)` and
the image of the second reversal.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}
  {κ : Type} [Fintype κ]

/-- A factorization `num = den • E ∘ D` transports to heterogeneously equal families, with the
casts of the source and target data. -/
theorem RationalFamily.num_eq_of_heq
    {B₁ B₂ B₁' B₂' : BlockShape N} (hB : B₁ = B₂) (hB' : B₁' = B₂')
    {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂} (hπ : HEq π₁ π₂)
    {π₁' : Blocks.{uF, uV} T B₁'} {π₂' : Blocks.{uF, uV} T B₂'} (hπ' : HEq π₁' π₂')
    {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ} {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} (hθ : HEq θ₁ θ₂)
    {θ₁' : (κ → ℂ) → Fin B₁'.length → ℂ} {θ₂' : (κ → ℂ) → Fin B₂'.length → ℂ}
    (hθ' : HEq θ₁' θ₂')
    {P₁ : RationalFamily π₁ π₁' θ₁ θ₁'} {P₂ : RationalFamily π₂ π₂' θ₂ θ₂'} (hP : HEq P₁ P₂)
    {C : BlockShape N} {J : Blocks.{uF, uV} T C} {μ : (κ → ℂ) → Fin C.length → ℂ}
    (E : ∀ t, InducedMap T C J (μ t) π₁' (θ₁' t)) (D : ∀ t, InducedMap T B₁ π₁ (θ₁ t) J (μ t))
    (h : ∀ t, P₁.num t = P₁.denAt t • (E t).comp (D t)) (t : κ → ℂ) :
    letI := T.topology
    P₂.num t = P₂.denAt t •
      ((inducedCast T hB' hπ' (heq_apply_of_heq hB' hθ' t)).toIntertwiningMap.comp (E t)).comp
        ((D t).comp
          (inducedCast T hB.symm hπ.symm (heq_apply_of_heq hB.symm hθ.symm t)).toIntertwiningMap) := by
  subst hB hB'
  cases hπ
  cases hπ'
  cases hθ
  cases hθ'
  cases hP
  rw [h t]
  rfl

end Transport

section MergeGeneric

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {κ : Type} [Fintype κ]

local notation "𝕋" => F.canonicalTopologicalData

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The merge move: two block-diagonal reversals with a common source datum, the second the
composite of the first with `ρ` (`hw`), turn numerators of `N(y, π₀)` with values in the image
of the first reversal (and covering it at `t₀`) into the same for `N(τ y, π₀)` and the second
reversal, where `ρ` is `τ` on the target of the first reversal. The restricted presentations
`X` and `Z` are regular at `t₀`, and each full presentation `Pᵢ` is regular at the refined
image of the supplied parameter `sᵢ` under its own affine map `μᵢ`; these witnesses form the
two affine restrictions. -/
theorem mergeMove_generic (hC : NormalizedCocycleStatement.{uF, uV})
    {B₀ : BlockShape N} (π₀ : Blocks.{uF, max uF uV} 𝕋 B₀)
    (hπ₀ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π₀ i).representation ∧ (π₀ i).IsAdmissible)
    (y : Equiv.Perm (Fin B₀.length)) (τ : Equiv.Perm (Fin (permutedShape B₀ y).length))
    (θ : (κ → ℂ) → Fin B₀.length → ℂ)
    (X : RationalFamily π₀ (permutedBlocks y π₀) θ (fun t => permutedParameter y (θ t)))
    (hX : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν y π₀) θ X)
    (Z : RationalFamily π₀
      (permutedBlocks ((show Equiv.Perm (Fin B₀.length) from τ) * y) π₀) θ
      (fun t => permutedParameter ((show Equiv.Perm (Fin B₀.length) from τ) * y) (θ t)))
    (hZ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      ((show Equiv.Perm (Fin B₀.length) from τ) * y) π₀) θ Z)
    (t₀ : κ → ℂ) (hXreg : X.IsRegularAt t₀) (hZreg : Z.IsRegularAt t₀)
    {C₁ : BlockShape N} (S₁ : BlockRefinement C₁) (δ₁ : ∀ g, Blocks.{uF, max uF uV} 𝕋 (S₁ g))
    (σ₁ : ∀ g, Equiv.Perm (Fin (S₁ g).length)) (v₁ : ∀ g, Fin (S₁ g).length → ℝ)
    (hδ₁ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (δ₁ g j).representation ∧ (δ₁ g j).IsAdmissible)
    (Q₁ : ∀ g, RationalFamily (δ₁ g) (permutedBlocks (σ₁ g) (δ₁ g)) id (permutedParameter (σ₁ g)))
    (hQ₁ : ∀ g, IsNormalizedPresentation F ψ ν (σ₁ g) (δ₁ g) (Q₁ g))
    (hQv₁ : ∀ g, (Q₁ g).IsRegularAt (fun j => (v₁ g j : ℂ)))
    (μ₁ : (κ → ℂ) → Fin C₁.length → ℂ) (c₁ : Fin C₁.length → ℂ) (n₁ : Fin C₁.length → κ → ℤ)
    (hμ₁ : ∀ t, μ₁ t = fun g => c₁ g + ∑ i, (n₁ g i : ℂ) * t i)
    (P₁ : RationalFamily (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁)
      (permutedBlocks (blockDiagonalPermutation C₁ S₁ σ₁)
        (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁))
      id (permutedParameter (blockDiagonalPermutation C₁ S₁ σ₁)))
    (hP₁ : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation C₁ S₁ σ₁)
      (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁) P₁)
    (s₁ : κ → ℂ) (hP₁reg : P₁.IsRegularAt (refinedParameter C₁ S₁ v₁ (μ₁ s₁)))
    {C₂ : BlockShape N} (S₂ : BlockRefinement C₂) (δ₂ : ∀ g, Blocks.{uF, max uF uV} 𝕋 (S₂ g))
    (σ₂ : ∀ g, Equiv.Perm (Fin (S₂ g).length)) (v₂ : ∀ g, Fin (S₂ g).length → ℝ)
    (hδ₂ : ∀ g j, letI := (𝕋).topology
      Representation.IsIrreducible (δ₂ g j).representation ∧ (δ₂ g j).IsAdmissible)
    (Q₂ : ∀ g, RationalFamily (δ₂ g) (permutedBlocks (σ₂ g) (δ₂ g)) id (permutedParameter (σ₂ g)))
    (hQ₂ : ∀ g, IsNormalizedPresentation F ψ ν (σ₂ g) (δ₂ g) (Q₂ g))
    (hQv₂ : ∀ g, (Q₂ g).IsRegularAt (fun j => (v₂ g j : ℂ)))
    (μ₂ : (κ → ℂ) → Fin C₂.length → ℂ) (c₂ : Fin C₂.length → ℂ) (n₂ : Fin C₂.length → κ → ℤ)
    (hμ₂ : ∀ t, μ₂ t = fun g => c₂ g + ∑ i, (n₂ g i : ℂ) * t i)
    (P₂ : RationalFamily (Parabolic.flattenedSmoothFamily F 𝕋 C₂ S₂ δ₂)
      (permutedBlocks (blockDiagonalPermutation C₂ S₂ σ₂)
        (Parabolic.flattenedSmoothFamily F 𝕋 C₂ S₂ δ₂))
      id (permutedParameter (blockDiagonalPermutation C₂ S₂ σ₂)))
    (hP₂ : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation C₂ S₂ σ₂)
      (Parabolic.flattenedSmoothFamily F 𝕋 C₂ S₂ δ₂) P₂)
    (s₂ : κ → ℂ) (hP₂reg : P₂.IsRegularAt (refinedParameter C₂ S₂ v₂ (μ₂ s₂)))
    (hBa : C₂.flatten S₂ = C₁.flatten S₁)
    (hπa : HEq (Parabolic.flattenedSmoothFamily F 𝕋 C₂ S₂ δ₂)
      (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁))
    (hθa : HEq (fun t => refinedParameter C₂ S₂ v₂ (μ₂ t))
      (fun t => refinedParameter C₁ S₁ v₁ (μ₁ t)))
    (ρ : Equiv.Perm (Fin (permutedShape (C₁.flatten S₁)
      (blockDiagonalPermutation C₁ S₁ σ₁)).length))
    (hw : HEq (blockDiagonalPermutation C₂ S₂ σ₂)
      ((show Equiv.Perm (Fin (C₁.flatten S₁).length) from ρ) *
        blockDiagonalPermutation C₁ S₁ σ₁))
    (Y : RationalFamily
      (permutedBlocks (blockDiagonalPermutation C₁ S₁ σ₁)
        (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁))
      (permutedBlocks ρ (permutedBlocks (blockDiagonalPermutation C₁ S₁ σ₁)
        (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁)))
      (fun t => permutedParameter (blockDiagonalPermutation C₁ S₁ σ₁)
        (refinedParameter C₁ S₁ v₁ (μ₁ t)))
      (fun t => permutedParameter ρ (permutedParameter (blockDiagonalPermutation C₁ S₁ σ₁)
        (refinedParameter C₁ S₁ v₁ (μ₁ t)))))
    (hY : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν ρ
      (permutedBlocks (blockDiagonalPermutation C₁ S₁ σ₁)
        (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁)))
      (fun t => permutedParameter (blockDiagonalPermutation C₁ S₁ σ₁)
        (refinedParameter C₁ S₁ v₁ (μ₁ t))) Y)
    (hB : permutedShape (C₁.flatten S₁) (blockDiagonalPermutation C₁ S₁ σ₁) = permutedShape B₀ y)
    (hπ : HEq (permutedBlocks (blockDiagonalPermutation C₁ S₁ σ₁)
      (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁)) (permutedBlocks y π₀))
    (hθf : HEq (fun t => permutedParameter (blockDiagonalPermutation C₁ S₁ σ₁)
        (refinedParameter C₁ S₁ v₁ (μ₁ t))) (fun t => permutedParameter y (θ t)))
    (hρ : HEq ρ τ)
    (hrange : ∀ t f, ∃ g, HEq (X.num t f) (reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t) g))
    (hinv : ∀ g, ∃ f,
      HEq (X.value t₀ f) (reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t₀) g)) :
    (∀ t f, ∃ g, HEq (Z.num t f) (reversalEmb.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t) g)) ∧
    (∀ g, ∃ f, HEq (Z.value t₀ f) (reversalEmb.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t₀) g)) := by
  -- the restricted presentations of the two block-diagonal reversals
  have hR₁ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (blockDiagonalPermutation C₁ S₁ σ₁) (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁))
      (fun t => refinedParameter C₁ S₁ v₁ (μ₁ t))
      (P₁.affineRestrict (fun t => refinedParameter C₁ S₁ v₁ (μ₁ t)) _ _
        (refinedParameter_comp_affine C₁ S₁ v₁ μ₁ c₁ n₁ hμ₁) ⟨s₁, hP₁reg⟩) :=
    ⟨P₁, hP₁, P₁.isRestrictionOf_affineRestrict _ _ _ _ _⟩
  have hR₂ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (blockDiagonalPermutation C₂ S₂ σ₂) (Parabolic.flattenedSmoothFamily F 𝕋 C₂ S₂ δ₂))
      (fun t => refinedParameter C₂ S₂ v₂ (μ₂ t))
      (P₂.affineRestrict (fun t => refinedParameter C₂ S₂ v₂ (μ₂ t)) _ _
        (refinedParameter_comp_affine C₂ S₂ v₂ μ₂ c₂ n₂ hμ₂) ⟨s₂, hP₂reg⟩) :=
    ⟨P₂, hP₂, P₂.isRestrictionOf_affineRestrict _ _ _ _ _⟩
  have hex := exists_restrictedPresentation_heq.{uF, uV} ψ ν hBa hπa hw hθa _ hR₂
  have hflat : ∀ k, letI := (𝕋).topology
      Representation.IsIrreducible ((Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁) k).representation ∧
        ((Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁) k).IsAdmissible :=
    fun k => hδ₁ _ _
  have hcoc := fun t => restrictedCocycle hC ψ ν (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁) hflat
    (blockDiagonalPermutation C₁ S₁ σ₁) (show Equiv.Perm (Fin (C₁.flatten S₁).length) from ρ)
    (fun t => refinedParameter C₁ S₁ v₁ (μ₁ t)) _ Y hex.choose hR₁ hY hex.choose_spec.1 t
  have hfac₁ := blockDiagonal_affineRestrict_num.{uF, uV} ψ ν C₁ S₁ δ₁ σ₁ v₁ hδ₁ Q₁ hQ₁ hQv₁ P₁ hP₁
    μ₁ c₁ n₁ hμ₁ s₁ hP₁reg
  have hfac₂ := RationalFamily.num_eq_of_heq hBa (permutedShape_heq_of_heq hBa hw) hπa
    (permutedBlocks_heq_of_heq hBa hπa hw) hθa (permutedParameterFun_heq_of_heq hBa hθa hw)
    hex.choose_spec.2 (fun t => reversalEmb.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t))
    (fun t => reversalQuot.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t))
    (blockDiagonal_affineRestrict_num.{uF, uV} ψ ν C₂ S₂ δ₂ σ₂ v₂ hδ₂ Q₂ hQ₂ hQv₂ P₂ hP₂
      μ₂ c₂ n₂ hμ₂ s₂ hP₂reg)
  -- the second embedding, cast to the permuted target of the first reversal
  let E₂ := fun t => (inducedCast 𝕋 (permutedShape_heq_of_heq hBa hw)
      (permutedBlocks_heq_of_heq hBa hπa hw)
      (permutedParameter_heq_of_heq hBa (heq_apply_of_heq hBa hθa t) hw)).toIntertwiningMap.comp
        (reversalEmb.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t))
  let e₂ := (mapCompactChart (blockTensorCast 𝕋 (permutedShape_heq_of_heq hBa hw)
      (permutedBlocks_heq_of_heq hBa hπa hw)).toLinearMap).comp
        (reversalEmbChart.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂)
  have he₂ : ∀ t f, compactRestriction (E₂ t f) = e₂ (compactRestriction f) := fun t f =>
    (compactRestriction_inducedCast 𝕋 _ _ _ _).trans
      (congrArg _ (compactRestriction_reversalEmb.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t) f))
  have hmerge := exists_family_of_factorizations.{uF, max uF uV} _ hex.choose Y
    (fun t => reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t))
    (reversalEmbChart.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁)
    (fun t f => compactRestriction_reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t) f)
    E₂ e₂ he₂
    (fun t => (inducedCast 𝕋 (permutedShape_heq_of_heq hBa hw)
      (permutedBlocks_heq_of_heq hBa hπa hw)
      (permutedParameter_heq_of_heq hBa (heq_apply_of_heq hBa hθa t) hw)).injective.comp
        (reversalEmb_injective.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t)))
    (fun t => reversalQuot.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t))
    (reversalQuotChart.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁)
    (fun t f => compactRestriction_reversalQuot.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t) f)
    (fun t => reversalQuot_surjective.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t))
    (fun t => (reversalQuot.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t)).comp
      (inducedCast 𝕋 hBa.symm hπa.symm (heq_apply_of_heq hBa.symm hθa.symm t)).toIntertwiningMap)
    ((reversalQuotChart.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂).comp
      (mapCompactChart (blockTensorCast 𝕋 hBa.symm hπa.symm).toLinearMap))
    (fun t f => (compactRestriction_reversalQuot.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t) _).trans
      (congrArg _ (compactRestriction_inducedCast 𝕋 _ _ _ f)))
    (fun t => (reversalQuot_surjective.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t)).comp
      (inducedCast 𝕋 hBa.symm hπa.symm (heq_apply_of_heq hBa.symm hθa.symm t)).surjective)
    hcoc hfac₁ hfac₂
  have hM := hmerge.choose_spec
  have hone : regularEval 𝕋 1 t₀ ≠ 0 := by
    rw [regularEval_one]
    exact one_ne_zero
  have hmain := move_generic.{uF, uV} ψ ν hC π₀ hπ₀ y τ θ X hX Z hZ t₀ hXreg hZreg ρ
    (permutedBlocks (blockDiagonalPermutation C₁ S₁ σ₁)
      (Parabolic.flattenedSmoothFamily F 𝕋 C₁ S₁ δ₁))
    (fun t => permutedParameter (blockDiagonalPermutation C₁ S₁ σ₁)
      (refinedParameter C₁ S₁ v₁ (μ₁ t)))
    Y hY hmerge.choose (hM.1 t₀) (hM.2.1 t₀)
    (fun t => reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t))
    (reversalEmbChart.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁)
    (fun t f => compactRestriction_reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t) f)
    (fun t => reversalEmb_injective.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t))
    E₂ e₂ he₂ 1 1 hone hone hM.2.2 hB hπ hθf hρ
    (fun t f => ⟨(hrange t f).choose, eq_of_heq ((hrange t f).choose_spec.trans
      (inducedCast_heq.{uF, max uF uV} 𝕋 hB hπ (heq_apply_of_heq hB hθf t)
        (reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t) (hrange t f).choose)).symm)⟩)
    (fun g => ⟨(hinv g).choose, eq_of_heq ((hinv g).choose_spec.trans
      (inducedCast_heq.{uF, max uF uV} 𝕋 hB hπ (heq_apply_of_heq hB hθf t₀)
        (reversalEmb.{uF, uV} 𝕋 C₁ S₁ δ₁ σ₁ v₁ Q₁ (μ₁ t₀) g)).symm)⟩)
  refine ⟨fun t f => ⟨(hmain.1 t f).choose, ?_⟩, fun g => ⟨(hmain.2 g).choose, ?_⟩⟩
  · exact (heq_of_eq (hmain.1 t f).choose_spec).trans
      ((inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).trans
        (inducedCast_heq.{uF, max uF uV} 𝕋 (permutedShape_heq_of_heq hBa hw)
          (permutedBlocks_heq_of_heq hBa hπa hw)
          (permutedParameter_heq_of_heq hBa (heq_apply_of_heq hBa hθa t) hw)
          (reversalEmb.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t) (hmain.1 t f).choose)))
  · have hf := (hmain.2 g).choose_spec
    exact (heq_of_eq hf).trans
      ((inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).trans
        (inducedCast_heq.{uF, max uF uV} 𝕋 (permutedShape_heq_of_heq hBa hw)
          (permutedBlocks_heq_of_heq hBa hπa hw)
          (permutedParameter_heq_of_heq hBa (heq_apply_of_heq hBa hθa t₀) hw)
          (reversalEmb.{uF, uV} 𝕋 C₂ S₂ δ₂ σ₂ v₂ Q₂ (μ₂ t₀) g)))

end MergeGeneric

end Langlands.NormalizedIntertwining
