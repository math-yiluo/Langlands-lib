import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

/-!
# Comparing images of normalized operators through a chain of factorizations

The cocycle relation for values identifies a normalized operator with the composite of the
operators for a factorization of its permutation. This module records that relation for
values and derives an inclusion of images: if `N(β, αμZ)` has its image inside the image of
`N(βαμ, Z)`, then the image of `N(γβα, μZ)` lies inside the image of `N(γβαμ, Z)`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

set_option maxHeartbeats 1000000 in
/-- The cocycle relation for values of normalized operators: `N(σ'σ, π, s)` is the composite
of `N(σ, π, s)` and `N(σ', σπ, σs)`. -/
theorem normalizedValue_comp (hcoc : NormalizedCocycleStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ σ' : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    {A₁ : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s)}
    {A₂ : InducedMap F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ s) (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ' (permutedParameter σ s))}
    {A₃ : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (σ' * σ) π)
      (permutedParameter (σ' * σ) s)}
    (h₁ : IsNormalizedValue F ψ ν σ π s A₁)
    (h₂ : IsNormalizedValue F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π)
      (permutedParameter σ s) A₂)
    (h₃ : IsNormalizedValue F ψ ν (σ' * σ) π s A₃) : A₃ = A₂.comp A₁ := by
  obtain ⟨P₁, hP₁, hr₁, rfl⟩ := h₁
  obtain ⟨Q, hQ, hrQ, rfl⟩ := h₂
  obtain ⟨P₃, hP₃, hr₃, rfl⟩ := h₃
  exact value_eq_comp_of_normalized hcoc hπ hP₁ hQ hP₃ hr₁ hrQ hr₃

/-- A normalized operator holomorphic at a point has a value there. -/
theorem IsNormalizedHolomorphicAt.exists_value {N : ℕ} {B : BlockShape N}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B} {σ : Equiv.Perm (Fin B.length)}
    {s : Fin B.length → ℂ} (h : IsNormalizedHolomorphicAt F ψ ν σ π s) :
    ∃ A, IsNormalizedValue F ψ ν σ π s A := by
  obtain ⟨P, hP, hreg⟩ := h
  exact ⟨P.value s, P, hP, hreg, rfl⟩

set_option maxHeartbeats 4000000 in
/-- Inclusion of images through a chain of factorizations. Let `y₁ = αμ`. Suppose the
normalized operators `N(α, μZ, μz)`, `N(γβ, y₁Z, y₁z)`, `N(β, y₁Z, y₁z)`, `N(γ, βy₁Z, βy₁z)`
and `N(βy₁, Z, z)` are holomorphic, and the image of `N(β, y₁Z, y₁z)` lies in the image of
`N(βy₁, Z, z)`. Then the image of `N(γβα, μZ, μz)` lies in the image of `N(γβαμ, Z, z)`. -/
theorem normalized_range_le_of_chain (hcoc : NormalizedCocycleStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hZ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z i).representation ∧ (Z i).IsAdmissible)
    (z : Fin B.length → ℂ) (μ α β γ y₁ : Equiv.Perm (Fin B.length)) (hy₁ : y₁ = α * μ)
    (hα : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B μ) α (permutedBlocks μ Z)
      (permutedParameter μ z))
    (hγβ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B y₁) (γ * β)
      (permutedBlocks y₁ Z) (permutedParameter y₁ z))
    (hβ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B y₁) β
      (permutedBlocks y₁ Z) (permutedParameter y₁ z))
    (hγ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (permutedShape B y₁) β) γ
      (permutedBlocks (B := permutedShape B y₁) β (permutedBlocks y₁ Z))
      (permutedParameter (B := permutedShape B y₁) β (permutedParameter y₁ z)))
    (hβy : IsNormalizedHolomorphicAt F ψ ν (β * y₁) Z z)
    (hSI : ∀ A A', IsNormalizedValue F ψ ν (B := permutedShape B y₁) β (permutedBlocks y₁ Z)
        (permutedParameter y₁ z) A → IsNormalizedValue F ψ ν (β * y₁) Z z A' →
        ∀ f, ∃ g, A' g = A f)
    (Y₂ : InducedMap F.canonicalTopologicalData (permutedShape B μ) (permutedBlocks μ Z)
      (permutedParameter μ z)
      (permutedBlocks (B := permutedShape B μ) (γ * β * α) (permutedBlocks μ Z))
      (permutedParameter (B := permutedShape B μ) (γ * β * α) (permutedParameter μ z)))
    (Y₃ : InducedMap F.canonicalTopologicalData B Z z (permutedBlocks (γ * β * α * μ) Z)
      (permutedParameter (γ * β * α * μ) z))
    (hY₂ : IsNormalizedValue F ψ ν (B := permutedShape B μ) (γ * β * α) (permutedBlocks μ Z)
      (permutedParameter μ z) Y₂)
    (hY₃ : IsNormalizedValue F ψ ν (γ * β * α * μ) Z z Y₃) :
    ∀ f, ∃ g, Y₃ g = Y₂ f := by
  subst hy₁
  have hZμ (i : Fin (permutedShape B μ).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (permutedBlocks μ Z i).representation ∧
        (permutedBlocks μ Z i).IsAdmissible := hZ (μ⁻¹ i)
  have hZαμ (i : Fin (permutedShape B (α * μ)).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (permutedBlocks (α * μ) Z i).representation ∧
        (permutedBlocks (α * μ) Z i).IsAdmissible := hZ ((α * μ)⁻¹ i)
  obtain ⟨Aα, hAα⟩ := hα.exists_value
  obtain ⟨Aγβ, hAγβ⟩ := hγβ.exists_value
  obtain ⟨Aβ, hAβ⟩ := hβ.exists_value
  obtain ⟨Aγ, hAγ⟩ := hγ.exists_value
  obtain ⟨Aβy, hAβy⟩ := hβy.exists_value
  have h₁ : Y₂ = Aγβ.comp Aα := normalizedValue_comp hcoc hZμ hAα hAγβ hY₂
  have h₂ : Aγβ = Aγ.comp Aβ := normalizedValue_comp hcoc hZαμ hAβ hAγ hAγβ
  have h₃ : Y₃ = Aγ.comp Aβy := normalizedValue_comp hcoc hZ hAβy hAγ hY₃
  intro f
  obtain ⟨g, hg⟩ := hSI Aβ Aβy hAβ hAβy (Aα f)
  refine ⟨g, ?_⟩
  rw [h₃, h₁, h₂]
  change Aγ (Aβy g) = Aγ (Aβ (Aα f))
  rw [hg]

end Langlands.NormalizedIntertwining
