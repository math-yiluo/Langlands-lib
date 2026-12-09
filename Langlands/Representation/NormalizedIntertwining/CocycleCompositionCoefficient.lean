import Langlands.Representation.NormalizedIntertwining.CocycleGammaComposition
import Langlands.Representation.Schur.RationalPoints

/-! # The scalar of an opposite composition from its local coefficients -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}

/-- On an irreducible induced representation, an operator to the induction indexed by the
identity permutation is a scalar multiple of the canonical identification. -/
private theorem scalar_of_inducedEndomorphism {τ : Equiv.Perm (Fin B.length)}
    (hτ : τ = 1) (hirr : letI := T.topology; (induced T B π s).IsIrreducible)
    (A : InducedMap T B π s (permutedBlocks τ π) (permutedParameter τ s)) :
    ∃ c : ℂ, A = c • inducedIdentity π s hτ := by
  subst τ
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let := T.generalLinearSecondCountableTopology N
  obtain ⟨c, hc, _⟩ := Schur.separableSmooth_scalarEndomorphism
    (induced T B π s).representation (induced T B π s).isSmooth hirr A
  exact ⟨c, hc⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- On an irreducible induced representation, two inverse local coefficient
equations determine the scalar of the opposite composition. The source and
final functionals agree under the identity indexed by the square of the swap. -/
theorem oppositeCompositionIsScalar_of_coefficients
    {σ : Equiv.Perm (Fin B.length)} (hσ : σ * σ = 1)
    (M₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (M₂ : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ))
    (hirr : letI := T.topology; (induced T B π s).IsIrreducible)
    (Λ : induced T B π s →ₗ[ℂ] ℂ)
    (Λ' : induced T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s) →ₗ[ℂ] ℂ)
    (Λ'' : induced T (permutedShape B (σ * σ)) (permutedBlocks (σ * σ) π)
      (permutedParameter (σ * σ) s) →ₗ[ℂ] ℂ)
    (hΛ : Λ ≠ 0) (hI : ∀ f, Λ'' (inducedIdentity π s hσ f) = Λ f)
    {c₁ c₂ : ℂ}
    (h₁ : ∀ f, c₁ * Λ' (M₁.value s f) = Λ f)
    (h₂ : ∀ f, c₂ * Λ'' (M₂.value (permutedParameter σ s) f) = Λ' f) :
    OppositeCompositionIsScalar π σ hσ M₁ M₂ s (c₂ * c₁) := by
  let A : InducedMap T B π s (permutedBlocks (σ * σ) π) (permutedParameter (σ * σ) s) :=
    (M₂.value (permutedParameter σ s)).comp (M₁.value s)
  let I := inducedIdentity π s hσ
  obtain ⟨a, ha⟩ := scalar_of_inducedEndomorphism hσ hirr A
  have hΛA (f : induced T B π s) : Λ'' (A f) = a * Λ f := by
    rw [ha]
    change Λ'' (a • I f) = a * Λ f
    rw [map_smul, hI, smul_eq_mul]
  have hscaled : (c₂ * c₁ * a) • Λ = (1 : ℂ) • Λ := by
    apply LinearMap.ext
    intro f
    change (c₂ * c₁ * a) * Λ f = 1 * Λ f
    calc
      (c₂ * c₁ * a) * Λ f = c₁ * (c₂ * (a * Λ f)) := by ring
      _ = c₁ * (c₂ * Λ'' (A f)) := by rw [hΛA]
      _ = 1 * Λ f := by
        change c₁ * (c₂ * Λ'' (M₂.value (permutedParameter σ s) (M₁.value s f))) = _
        rw [h₂, h₁, one_mul]
  have hscalar : c₂ * c₁ * a = 1 := (smul_left_injective ℂ hΛ) hscaled
  change (c₂ * c₁) • A = I
  rw [ha, smul_smul, hscalar, one_smul]

end Langlands.NormalizedIntertwining
