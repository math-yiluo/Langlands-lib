import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapGeneric

/-!
# A move on the items invariant for abstract data

`embeddedImage_transfer` with the presentations of `N(y, π₀)` and `N(τ y, π₀)` transported from a datum
`D = y π₀` given up to equality, for an arbitrary family `M` of the blocks and an arbitrary
cleared identity relating `M` and the presentation `Y` of `N(ρ, ·)` on `D`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section MoveGeneric

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {κ : Type} [Fintype κ]

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 4000000 in
/-- A move on the items invariant. Let the restricted presentations `X` of `N(y, π₀)` and `Z`
of `N(τ y, π₀)` be regular at `t₀`, let the numerators of `X` take values in, and its value at
`t₀` cover, the image of the injective map `E₁` (cast to `y π₀`). Let `M` be regular at `t₀`
with surjective value there, and let the cleared identity `a Y.den E₂ M.num = b M.den Y.num E₁`
hold with `a(t₀) ≠ 0` and `b(t₀) ≠ 0`. Then the same holds for `Z` and `E₂`. -/
theorem move_generic (hC : NormalizedCocycleStatement.{uF, uV})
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
    {D : BlockShape N} (ρ : Equiv.Perm (Fin D.length)) (πD : Blocks.{uF, max uF uV} 𝕋 D)
    (θD : (κ → ℂ) → Fin D.length → ℂ)
    (Y : RationalFamily πD (permutedBlocks ρ πD) θD (fun t => permutedParameter ρ (θD t)))
    (hY : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν ρ πD) θD Y)
    {C₁ C₂ : BlockShape N} {J₁ : Blocks.{uF, max uF uV} 𝕋 C₁}
    {J₂ : Blocks.{uF, max uF uV} 𝕋 C₂}
    {μ₁ : (κ → ℂ) → Fin C₁.length → ℂ} {μ₂ : (κ → ℂ) → Fin C₂.length → ℂ}
    (M : RationalFamily J₁ J₂ μ₁ μ₂) (hMreg : M.IsRegularAt t₀)
    (hMs : Function.Surjective (M.value t₀))
    (E₁ : ∀ t, InducedMap 𝕋 C₁ J₁ (μ₁ t) πD (θD t))
    (e₁ : CompactChart 𝕋 C₁ J₁ →ₗ[ℂ] CompactChart 𝕋 D πD)
    (he₁ : ∀ t f, compactRestriction (E₁ t f) = e₁ (compactRestriction f))
    (hE₁ : ∀ t, Function.Injective (E₁ t))
    (E₂ : ∀ t, InducedMap 𝕋 C₂ J₂ (μ₂ t) (permutedBlocks ρ πD) (permutedParameter ρ (θD t)))
    (e₂ : CompactChart 𝕋 C₂ J₂ →ₗ[ℂ] CompactChart 𝕋 (permutedShape D ρ) (permutedBlocks ρ πD))
    (he₂ : ∀ t f, compactRestriction (E₂ t f) = e₂ (compactRestriction f))
    (a b : RegularFunction 𝕋 κ) (ha : regularEval 𝕋 a t₀ ≠ 0) (hb : regularEval 𝕋 b t₀ ≠ 0)
    (hmove : ∀ t, (regularEval 𝕋 a t * Y.denAt t) • (E₂ t).comp (M.num t) =
      (regularEval 𝕋 b t * M.denAt t) • (Y.num t).comp (E₁ t))
    (hB : D = permutedShape B₀ y) (hπ : HEq πD (permutedBlocks y π₀))
    (hθf : HEq θD (fun t => permutedParameter y (θ t))) (hρ : HEq ρ τ)
    (hrange : ∀ t f, ∃ g, X.num t f =
      inducedCast 𝕋 hB hπ (heq_apply_of_heq hB hθf t) (E₁ t g))
    (hinv : ∀ g, ∃ f, X.value t₀ f =
      inducedCast 𝕋 hB hπ (heq_apply_of_heq hB hθf t₀) (E₁ t₀ g)) :
    (∀ t f, ∃ g, Z.num t f = inducedCast 𝕋 (permutedShape_heq_of_heq hB hρ)
      (permutedBlocks_heq_of_heq hB hπ hρ)
      (permutedParameter_heq_of_heq hB (heq_apply_of_heq hB hθf t) hρ) (E₂ t g)) ∧
    (∀ g, ∃ f, Z.value t₀ f = inducedCast 𝕋 (permutedShape_heq_of_heq hB hρ)
      (permutedBlocks_heq_of_heq hB hπ hρ)
      (permutedParameter_heq_of_heq hB (heq_apply_of_heq hB hθf t₀) hρ) (E₂ t₀ g)) := by
  have hexX := RationalFamily.exists_heq_target (κ := κ) hB.symm hπ.symm hθf.symm X
  have hexZ := RationalFamily.exists_heq_target (κ := κ)
    (permutedShape_heq_of_heq hB hρ).symm (permutedBlocks_heq_of_heq hB hπ hρ).symm
    (permutedParameterFun_heq_of_heq hB hθf hρ).symm Z
  have hcoc := fun t => swap_hcoc_generic.{uF, uV} ψ ν hC π₀ hπ₀ y τ θ X hX Z hZ ρ πD θD Y hY hB hπ
    hθf hρ hexX.choose hexX.choose_spec hexZ.choose hexZ.choose_spec t
  have hXnum (t : κ → ℂ) (f) := RationalFamily.heq_num (κ := κ) rfl hB.symm HEq.rfl hπ.symm HEq.rfl
    hθf.symm hexX.choose_spec t (x₁ := f) (x₂ := f) HEq.rfl
  have hZnum (t : κ → ℂ) (f) := RationalFamily.heq_num (κ := κ) rfl
    (permutedShape_heq_of_heq hB hρ).symm HEq.rfl (permutedBlocks_heq_of_heq hB hπ hρ).symm HEq.rfl
    (permutedParameterFun_heq_of_heq hB hθf hρ).symm hexZ.choose_spec t (x₁ := f) (x₂ := f) HEq.rfl
  have hmain := embeddedImage_transfer.{uF, max uF uV} hexX.choose Y hexZ.choose M E₁ e₁ he₁ hE₁ E₂ e₂ he₂
    a b hcoc hmove
    (fun t f => by
      have hg := (hrange t f).choose_spec
      exact ⟨(hrange t f).choose, eq_of_heq (((hXnum t f).2.symm.trans (heq_of_eq hg)).trans
        (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _))⟩)
    (by
      change hexX.choose.denAt t₀ ≠ 0
      rw [← (hXnum t₀ 0).1]
      exact hXreg)
    (by
      change hexZ.choose.denAt t₀ ≠ 0
      rw [← (hZnum t₀ 0).1]
      exact hZreg)
    hMreg ha hb hMs
    (fun g => by
      have hf := (hinv g).choose_spec
      refine ⟨(hinv g).choose, eq_of_heq ?_⟩
      have hv := RationalFamily.heq_value (κ := κ) rfl hB.symm HEq.rfl hπ.symm HEq.rfl hθf.symm
        hexX.choose_spec t₀ (x₁ := (hinv g).choose) (x₂ := (hinv g).choose) HEq.rfl
      exact (hv.symm.trans (heq_of_eq hf)).trans (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _))
  refine ⟨fun t f => ?_, fun g => ?_⟩
  · have hg := (hmain.1 t f).choose_spec
    exact ⟨(hmain.1 t f).choose, eq_of_heq (((hZnum t f).2.trans (heq_of_eq hg)).trans
      (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).symm)⟩
  · have hf := (hmain.2 g).choose_spec
    refine ⟨(hmain.2 g).choose, eq_of_heq ?_⟩
    have hv := RationalFamily.heq_value (κ := κ) rfl (permutedShape_heq_of_heq hB hρ).symm HEq.rfl
      (permutedBlocks_heq_of_heq hB hπ hρ).symm HEq.rfl
      (permutedParameterFun_heq_of_heq hB hθf hρ).symm hexZ.choose_spec t₀
      (x₁ := (hmain.2 g).choose) (x₂ := (hmain.2 g).choose) HEq.rfl
    exact (hv.trans (heq_of_eq hf)).trans (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).symm

end MoveGeneric

end Langlands.NormalizedIntertwining
