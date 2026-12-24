import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps
import Langlands.Endoscopy.TransferFactor.ADataChangeReduction

/-! # The `a`-data step of Theorem 3.7.A for `Weil.IsQuasiSplitTransferData` (reduction)

This module proves `Weil.DeltaZeroADataChangeReductionStatement`: the change of `Δ_I`
(`Weil.DeltaIADataChangeStatement`, Langlands–Shelstad Lemma 3.2.C) implies that `Δ_0` does not
depend on the `a`-data. `Δ_II` is multiplied by the inverse factor (Lemma 3.3.C,
`deltaII_aDataChange` of `Langlands.Endoscopy.TransferFactor.ADataChangeReduction`), and `Δ_III₁`,
`Δ_III₂` and `Δ_IV` do not involve the `a`-data. The proof uses the hypothesis
`Weil.IsQuasiSplitTransferData` only by passing it to `Weil.DeltaIADataChangeStatement`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

open Classical in
/-- Langlands–Shelstad's a-data step of Theorem 3.7.A from the change of `Δ_I` (Lemma 3.2.C), for
the data `Weil.IsQuasiSplitTransferData`: `Δ_I` is multiplied by `∏ χ_α(b_α)` and `Δ_II` by its
inverse (Lemma 3.3.C, `deltaII_aDataChange`), and `Δ_III₁`, `Δ_III₂`, `Δ_IV` do not involve the
`a`-data. -/
theorem deltaZeroADataChangeReduction : Weil.DeltaZeroADataChangeReductionStatement.{u} := by
  unfold Weil.DeltaZeroADataChangeReductionStatement Weil.DeltaZeroADataChangeStatement
  intro hI F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH v
    hdata γH γG c aData hreg hc hc'
  have hroots : Set.range c.rootDatum.root = rootSet K c.inclusion := hc.rootDatum.2.1
  have hfin : (rootSet K c.inclusion).Finite := by
    rw [← hroots]
    exact Set.finite_range _
  have hRgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinset K c.inclusion,
      characterLattice.galoisRepresentation F K c.torus σ α ∈ rootFinset K c.inclusion := by
    intro σ α hα
    rw [mem_rootFinset hfin] at hα ⊢
    exact (mem_roots_galois_iff F K c.inclusion σ α).2 hα
  have hRneg : ∀ α ∈ rootFinset K c.inclusion, -α ∈ rootFinset K c.inclusion := by
    intro α hα
    rw [mem_rootFinset hfin, ← hroots] at hα ⊢
    exact c.rootDatum.neg_mem_range_root_iff.2 hα
  have hRHneg : ∀ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      -α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro α hα
    rw [← Finset.mem_coe, ← hc.rootsH] at hα ⊢
    exact c.rootDatumH.neg_mem_range_root_iff.2 hα
  have hgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      characterLattice.galoisRepresentation F K c.torus σ α ∈ rootFinset K c.inclusion \
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro σ α hα
    rw [Finset.mem_sdiff] at hα ⊢
    refine ⟨hRgal σ α hα.1, fun h => hα.2 ?_⟩
    have := rootFinsetFrom_galois hfin σ⁻¹ h
    rwa [Representation.inv_self_apply] at this
  have hneg : ∀ α ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      -α ∈ rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro α hα
    rw [Finset.mem_sdiff] at hα ⊢
    exact ⟨hRneg α hα.1, fun h => hα.2 (by simpa using hRHneg _ h)⟩
  set X := aDataChangeFactor (characterLattice.galoisRepresentation F K c.torus)
    (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
    c.chi c.aData aData with hX
  have hII : deltaIIOf K c.inclusion c.inclusionH c.embedding aData c.chi c.point =
      deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point * ((X⁻¹ : ℂˣ) : ℂ) :=
    deltaII_aDataChange hc.aDatum hc'.aDatum hc.chiDatum
      (isRationalPoint_pointValues F K c.torus _) hgal hneg
  have hI' : deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT =
      deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT * X :=
    hI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c aData hreg hc hc'
  have key : ∀ A B x y d₁ d₂ d₃ : ℂ, x * y = 1 →
      A * B * d₁ * d₂ * d₃ = A * x * (B * y) * d₁ * d₂ * d₃ := by
    intro A B x y d₁ d₂ d₃ h
    linear_combination (-(A * B * d₁ * d₂ * d₃)) * h
  simp only [deltaZero]
  rw [hI', hII, Units.val_mul]
  exact key _ _ _ _ _ _ _ (Units.mul_inv X)

end Langlands.Endoscopy.TransferFactor.Weil
