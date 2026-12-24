import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof

/-! # The transport step of Langlands–Shelstad Theorem 3.7.A, Weil-type group: the reduction

This module proves `Weil.DeltaZeroTransportReductionStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`): for the data of
`Weil.IsQuasiSplitTransferData`, the centralizer bridge `Weil.ChoiceCentralizerLeTorusStatement`,
the uniqueness of `Δ_I` and `Δ_III₂` values and the three transport steps
`Weil.EndoscopicCentralizerLeTorusStatement`, `Weil.DeltaZeroTorusTransportStatement` and
`Weil.DeltaZeroAlongTransportStatement` imply `Weil.DeltaZeroTransportStatement`. The transported
choices are those given by `Weil.DeltaZeroAlongTransportStatement`; the factors of `deltaZero` are
compared through their values, using `deltaIIIOneValueEq` for `Δ_III₁`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The reduction of the transport step of Langlands–Shelstad Theorem 3.7.A, for the data of
`Weil.IsQuasiSplitTransferData`: the transported choices of `Weil.DeltaZeroAlongTransportStatement`
have the same `Δ_0`. -/
theorem deltaZeroTransportReduction : Weil.DeltaZeroTransportReductionStatement.{u} := by
  intro hC hI hIII2 hB hD hE F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH v hdata γH γG c c' hreg hc hc'
  obtain ⟨v₃, hv₃⟩ := hc.deltaIIIOne
  obtain ⟨-, -, ⟨-, -, ⟨h, hh, -⟩, -⟩, -, -⟩ := id hv₃
  obtain ⟨-, -, ⟨-, -, ⟨h', hh', -⟩, -⟩, -, -⟩ := hc'.deltaIIIOne.choose_spec
  have hT := hC F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc
  have hT' := hC F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c' hreg hc'
  have hH := hB F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc
  have hH' := hB F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c' hreg hc'
  obtain ⟨φ, φsc, ψ, hφ⟩ := hD F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
    c c' hreg hc hc' hT hT' hH hH' h h' hh hh'
  obtain ⟨aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom,
    rootHomH, hc'', hII, hIV, hIIII, hIIIT⟩ := hE F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH
      s₀ sH v hdata γH γG c c' hreg hc hc' hT hT' hH hH' h h' φ φsc ψ hφ
  refine ⟨aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom,
    rootHomH, hc'', ?_⟩
  obtain ⟨v₁, hv₁⟩ := hc.deltaI
  obtain ⟨w, hw⟩ := hc.deltaIIITwo
  obtain ⟨v₁', v₃', hv₁', hv₃', hprod⟩ := hIIII v₁ v₃ hv₁ hv₃
  have e1 := hI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc v₁ hv₁
  have e1' : deltaI F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) dsc aData sT = v₁' :=
    hI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
      { c' with
        aData := aData, chi := chi, weilChi := weilChi, sT := sT,
        rootDatum := rootDatum, base := base, rootDatumH := rootDatumH, baseH := baseH,
        dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } hreg hc'' v₁' hv₁'
  have e3 : deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT = v₃ :=
    deltaIIIOneValueEq F K G (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT v₃
      hT hv₃
  have e3' : deltaIIIOne F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) γG c'.image sT =
      v₃' :=
    deltaIIIOneValueEq F K G (choiceWithTorus a₀ c'.inclusion c'.isMaximal) γG c'.image sT
      v₃' hT' hv₃'
  have e2 := hIII2 F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg hc w hw
  have e2' : deltaIIITwo D rootDatum base rootDatumH baseH
      (characterLattice.galoisRepresentation F K c'.torus)
      (cocharacterLattice.galoisRepresentation F K c'.torus) q (pair c'.torus)
      (Abelianization.of c'.image) weilChi dualTorus rootHom rootHomH s₀ sH = w :=
    hIII2 F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
      { c' with
        aData := aData, chi := chi, weilChi := weilChi, sT := sT,
        rootDatum := rootDatum, base := base, rootDatumH := rootDatumH, baseH := baseH,
        dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } hreg hc'' w (hIIIT w hw)
  have hp : ((v₁' : ℂˣ) : ℂ) * (v₃' : ℂ) = (v₁ : ℂ) * (v₃ : ℂ) := by
    rw [← Units.val_mul, ← Units.val_mul, hprod]
  simp only [deltaZero]
  simp only [QuasiSplitChoice.image] at e2 e3 e2' e3' ⊢
  rw [e1, e1', e2, e2', e3, e3', hII, hIV]
  linear_combination
    (deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point * (w : ℂ) *
      (deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point : ℂ)) * hp

end Langlands.Endoscopy.TransferFactor.Weil
