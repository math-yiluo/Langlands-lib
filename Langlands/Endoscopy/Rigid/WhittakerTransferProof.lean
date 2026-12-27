import Langlands.Endoscopy.Rigid.WeilTransferStatement
import Langlands.Endoscopy.Rigid.LanglandsShelstadTransferProof
import Langlands.Endoscopy.Rigid.SL2PairingInverse

/-! # Relative transfer for the prime convention with pinned Weil data -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

section Inverse

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
  {D D' : StandardEndoscopicDatum L} {q : WF →* (K ≃ₐ[F] K)}

/-- The inverse datum keeps the Weil transfer data because it has the same group `𝓗`. -/
theorem _root_.Langlands.Endoscopy.TransferFactor.Weil.IsQuasiSplitTransferData.of_isInverseDatum
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
    {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {pair : TorusPairingFamily F K WF} {art : Subgroup WF → WF → Kˣ}
    {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : WF → ComplexGL L.n}
    (h : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hD : IsInverseDatum D D') :
    Weil.IsQuasiSplitTransferData D' q a₀ dsc dG dH ℓ pair art jH s₀ sH :=
  ⟨h.topologicalGroup, h.continuous, h.denseRange, h.reductive, h.reductiveH,
    h.rational, h.correspondence, h.dualG,
    by rw [hD.1]; exact h.dualH⟩

/-- `(H, 𝓗, ṡ⁻¹, η)` is a refined endoscopic datum refining `D' = (H, s⁻¹, η)` when
`(H, 𝓗, ṡ, η)` refines `D = (H, s, η)`. -/
theorem IsRefinedEndoscopicDatum.of_isInverseDatum
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    {dG : GaloisPinningData F K XG.G} {jG : PinnedDualTorus dG →* ComplexGL L.n}
    {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {jH : PinnedDualTorus dH →* ComplexGL L.n}
    {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH}
    (h : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s)
    (hD : IsInverseDatum D D') :
    IsRefinedEndoscopicDatum D' q XG dG jG xG XH hXH dH jH xH ℓ ζ s⁻¹ where
  dualGroup := h.dualGroup
  endoscopic := by
    have h₁ := h.endoscopic
    simp only [IsEndoscopicGroup] at h₁ ⊢
    rw [hD.1]
    exact h₁
  dualTori := h.dualTori
  center := h.center
  image := by
    obtain ⟨p, hp, hs⟩ := h.image
    refine ⟨p, hp, ?_⟩
    have e : pinnedCenter p (centerImage s⁻¹) = (pinnedCenter p (centerImage s))⁻¹ := by
      simp only [pinnedCenter, centerImage, MonoidHom.inv_comp]
    rw [hD.2, ← hs, e]
    exact map_inv jH _

end Inverse

/-- Kaletha's relative transfer identity for (5.10), obtained by using (5.1) with the
inverse refinement and the given Whittaker normalization for the inverse datum. -/
theorem rigidWhittakerWeilTransfer : RigidWhittakerWeilTransferStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ inv hinv W hW iotaT hiota hsurj WF _ _ L D q XG _ _ hXG dG jG xG
    XH _ _ _ hXH dH jH xH ℓ ζ s a₀ _ _ dsc pair art s₀ sH v hs hdata D' ε Δ _hε hΔ t u hu
    γ₁ δ₁ γ₂ δ₂ w₁ w₂ r _hm₁ _hm₂ hw₁ hw₂ hr
  refine rigidFactorTransfer_of_isWhittakerNormalized F K inv hinv W hW iotaT hiota hsurj WF L
    D' q XG hXG dG jG xG XH hXH dH jH xH ℓ ζ s⁻¹ (hs.refined.of_isInverseDatum hΔ.1)
    a₀ dsc pair art s₀ sH v (hdata.of_isInverseDatum hΔ.1) Δ ε hΔ.2 t u hu
    γ₁ δ₁ γ₂ δ₂ w₁ w₂ r ?_ ?_ hr
  · obtain ⟨a, b, hab, hw⟩ := hw₁
    exact ⟨a, b⁻¹, hab.inv, by rw [inv_inv, hw]⟩
  · obtain ⟨a, b, hab, hw⟩ := hw₂
    exact ⟨a, b⁻¹, hab.inv, by rw [inv_inv, hw]⟩

end Langlands.Endoscopy.Rigid
