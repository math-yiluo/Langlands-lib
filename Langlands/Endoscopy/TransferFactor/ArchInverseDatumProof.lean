import Langlands.Endoscopy.TransferFactor.ArchIndependenceReduction
import Langlands.Endoscopy.TransferFactor.ArchNormalizationStatements

/-! # The inverse endoscopic datum at an infinite place -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

open LocalDuality Data

universe u

private theorem inverse_pairing {F K : Type u} [Field F] [Field K] [Algebra F K]
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp)
    {κ : fixedDual (torusAction F K T)} {y : TorusH1 F K T} {v : ℂˣ}
    (h : HasSignValue F K T κ y v) : HasSignValue F K T κ⁻¹ y v⁻¹ := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := Arch.torusDuality F K Fact.out T hT
  apply (he _ _ _).1
  rw [map_inv, map_inv]
  exact congrArg Inv.inv ((he κ y v).2 h)

set_option maxHeartbeats 900000 in
/-- KS §5.5 in ordinary endoscopy. The datum with inverse endoscopic element
inverts exactly the two terms obtained from Tate–Nakayama duality. -/
theorem deltaZeroInverseDatum : DeltaZeroInverseDatumStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D D' q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH v hD hd γH γG c c' hreg hc hc'
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨J, hle, hcl, s, hs, hss, heq, hsp, z, hz, hco, hconj⟩ := D'
  change J = D.group ∧ s = D.s⁻¹ at hD
  obtain ⟨rfl, rfl⟩ := hD
  let D' : EndoscopicDatum L aL :=
    ⟨D.group, hle, hcl, D.s⁻¹, hs, hss, heq, hsp, z, hz, hco, hconj⟩
  have hd' : TransferFactor.Weil.IsQuasiSplitTransferData D' q a₀ dsc dG dH ℓ pair art jH s₀ sH :=
    ⟨hd.topologicalGroup, hd.continuous, hd.denseRange, hd.reductive, hd.reductiveH,
      hd.rational, hd.correspondence, hd.dualG, hd.dualH⟩
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  -- Keep the embedding and both sets of root data fixed.
  let b := { c with sT := c.sT⁻¹ }
  have hi : IsDeltaIValue F K a dsc c.aData b.sT (deltaI F K a dsc c.aData c.sT)⁻¹ := by
    obtain ⟨hr, ha, aSc, y, κ, haSc, hy, hκ, hp⟩ :=
      isDeltaIValue_deltaI F K a dsc c.aData c.sT hc.deltaI
    refine ⟨hr, ha, aSc, y, κ⁻¹, haSc, hy, ?_, inverse_pairing a.scPreimage_isTorus hp⟩
    change κ.val⁻¹ = _
    rw [hκ]
    rfl
  have hj : IsDeltaIIIOneValue F K a γG c.image b.sT
      (deltaIIIOne F K a γG c.image c.sT)⁻¹ := by
    obtain ⟨y, κ, hy, hκ, hp⟩ :=
      isDeltaIIIOneValue_deltaIIIOne F K a γG c.image c.sT hc.deltaIIIOne
    refine ⟨y, κ⁻¹, hy, ?_, inverse_pairing a.scPreimage_isTorus hp⟩
    change κ.val⁻¹ = _
    rw [hκ]
    rfl
  have hb : IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG b := by
    refine ⟨hc.rational, hc.admissible, hc.point, hc.aDatum, hc.chiDatum, hc.chi_weilChi,
      hc.rootDatum, hc.rootSubpairing, hc.rootsH, hc.dualTorus_eq, ?_, ⟨_, hi⟩,
      ⟨_, hj⟩, hc.deltaIIITwo⟩
    change c.dualTorus c.sT⁻¹ = D.s⁻¹
    exact (map_inv c.dualTorus c.sT).trans (congrArg Inv.inv hc.sT)
  -- Identify the two selected values with the inverse pairings.
  have hi' := deltaIChoiceValueEq F K W L aL D' q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd' γH γG b hreg hb _ hi
  have hcent := choiceCentralizerLeTorus F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH
    s₀ sH hd γH γG c hreg hc
  have hj' := deltaIIIOneValueEq F K G a γG c.image b.sT _ hcent hj
  refine (deltaZeroIndependence F K W L aL D' q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
    hd' γH γG c' b hreg hc' hb).trans ?_
  change (deltaI F K a dsc c.aData b.sT : ℂ) * choiceDeltaII c *
    (deltaIIIOne F K a γG c.image b.sT : ℂ) * choiceDeltaIIITwo D q pair s₀ sH c *
    choiceDeltaIV v c = _
  change deltaI F K a dsc c.aData b.sT = _ at hi'
  rw [hi', hj', Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  rfl

end Langlands.Endoscopy.TransferFactor.Arch.Weil
