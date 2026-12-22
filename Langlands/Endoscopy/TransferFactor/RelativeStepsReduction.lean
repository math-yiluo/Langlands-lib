import Langlands.Endoscopy.TransferFactor.RelativeSteps

/-! # Theorem 3.7.A of Langlands–Shelstad from its steps

`deltaZeroIndependenceReduction` proves `DeltaZeroIndependenceReductionStatement`: the transport
step and the three changes of choices for a fixed embedding imply that `deltaZero` does not depend
on the admissible choices.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Two root pairings with the same set of roots have the same roots as a finite set. -/
theorem pairingRootFinset_eq_of_range_eq {J X Y : Type*} [Fintype J] [AddCommGroup X]
    [AddCommGroup Y] {P P' : RootPairing J ℤ X Y} (h : Set.range P.root = Set.range P'.root) :
    pairingRootFinset P = pairingRootFinset P' := by
  apply Finset.coe_injective
  simp only [pairingRootFinset, Finset.coe_map, Finset.coe_univ, Set.image_univ]
  exact h

/-- Replacing the cochain `j(y)` by `j(x)` in `g = j(y) m s`: `j(x y⁻¹) g = j(x) m s`. -/
theorem map_mul_inv_mul_eq {A M : Type*} [CommGroup A] [Group M] (j : A →* M) (x y : A)
    (g m s : M) (h : g = j y * m * s) : j (x * y⁻¹) * g = j x * m * s := by
  rw [h, map_mul, map_inv]
  group

/-- If `g_H = j(c) g_G`, then `j(b) g_H = j(b c a⁻¹) (j(a) g_G)`. -/
theorem map_mul_eq_map_mul_mul {A M : Type*} [CommGroup A] [Group M] (j : A →* M) (a b c : A)
    (gG gH : M) (h : gH = j c * gG) : j b * gH = j (b * c * a⁻¹) * (j a * gG) := by
  rw [h, map_mul, map_mul, map_inv]
  group

theorem deltaZeroIndependenceReduction : DeltaZeroIndependenceReductionStatement.{u} := by
  intro hT hS hA hX F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v hdata γH γG c c' hreg hc hc'
  obtain ⟨aData₀, chi₀, weilChi₀, sT₀, rd₀, b₀, rdH₀, bH₀, dt₀, rh₀, rhH₀, hc₀, heq⟩ :=
    hT F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG c c' hreg hc hc'
  -- `c₁`: the `a`-data of `c'`, the other choices from the transported choices `c₀`.
  have hc₁ : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c' with
        chi := chi₀, weilChi := weilChi₀, sT := sT₀,
        rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
        dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } := by
    obtain ⟨-, hd', ha', aSc', cl', -, haSc', hcl', -, -⟩ := hc'.deltaI
    obtain ⟨-, -, -, -, -, κ₀, -, -, hκ₀, -⟩ := hc₀.deltaI
    exact
      { rational := hc₀.rational
        admissible := hc₀.admissible
        point := hc₀.point
        aDatum := hc'.aDatum
        chiDatum := hc₀.chiDatum
        chi_weilChi := hc₀.chi_weilChi
        rootDatum := hc₀.rootDatum
        rootSubpairing := hc₀.rootSubpairing
        rootsH := hc₀.rootsH
        dualTorus_eq := hc₀.dualTorus_eq
        sT := hc₀.sT
        deltaI := exists_isDeltaIValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) dsc
          c'.aData sT₀ hd' ha' aSc' haSc' cl' hcl' κ₀ hκ₀
        deltaIIIOne := hc₀.deltaIIIOne
        deltaIIITwo := hc₀.deltaIIITwo }
  -- `c₂`: the `a`-data and χ-data of `c'`, the other choices from `c₀`.
  have hc₂ : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c' with
        sT := sT₀, rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
        dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } := by
    obtain ⟨-, hgal, hgalH, hsub, hpair, cc₀, ⟨hspl, hsplH, cG₀, cH₀,
      ⟨-, Λ, S, u₀, u₁, hΛ, hw⟩, ⟨-, ΛH, SH, u₀H, u₁H, hΛH, hwH⟩, hrel⟩, -⟩ := hc₀.deltaIIITwo
    obtain ⟨-, -, -, -, -, -, ⟨-, -, -, -, ⟨hχ, -⟩, ⟨hχH, -⟩, -⟩, -⟩ := hc'.deltaIIITwo
    have hR : pairingRootFinset rd₀ = pairingRootFinset c'.rootDatum :=
      pairingRootFinset_eq_of_range_eq (hc₀.rootDatum.2.1.trans hc'.rootDatum.2.1.symm)
    have hRH : pairingRootFinset rdH₀ = pairingRootFinset c'.rootDatumH :=
      pairingRootFinset_eq_of_range_eq (hc₀.rootsH.trans hc'.rootsH.symm)
    -- The change of the χ-data cochains `r_p`, for `G` and for `H`.
    let aG : W → Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ := fun w =>
      chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rd₀.toLinearMap
          (pairingRootFinset rd₀) c'.weilChi (basePositive rd₀ b₀) Λ S u₀ u₁ w *
        (chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rd₀.toLinearMap
          (pairingRootFinset rd₀) weilChi₀ (basePositive rd₀ b₀) Λ S u₀ u₁ w)⁻¹
    let aH : W → Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ := fun w =>
      chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rdH₀.toLinearMap
          (pairingRootFinset rdH₀) c'.weilChi (basePositive rdH₀ bH₀) ΛH SH u₀H u₁H w *
        (chiCochain q (characterLattice.galoisRepresentation F K c'.torus) rdH₀.toLinearMap
          (pairingRootFinset rdH₀) weilChi₀ (basePositive rdH₀ bH₀) ΛH SH u₀H u₁H w)⁻¹
    refine
      { rational := hc₀.rational
        admissible := hc₀.admissible
        point := hc₀.point
        aDatum := hc'.aDatum
        chiDatum := hc'.chiDatum
        chi_weilChi := hc'.chi_weilChi
        rootDatum := hc₀.rootDatum
        rootSubpairing := hc₀.rootSubpairing
        rootsH := hc₀.rootsH
        dualTorus_eq := hc₀.dualTorus_eq
        sT := hc₀.sT
        deltaI := hc₁.deltaI
        deltaIIIOne := hc₀.deltaIIIOne
        deltaIIITwo := ?_ }
    refine ⟨_, hgal, hgalH, hsub, hpair, fun w => aH w * cc₀ w * (aG w)⁻¹,
      ⟨hspl, hsplH, fun w => dt₀ (aG w) * cG₀ w, fun w => dt₀ (aH w) * cH₀ w,
        ⟨hR ▸ hχ, Λ, S, u₀, u₁, hΛ, fun w => ?_⟩, ⟨hRH ▸ hχH, ΛH, SH, u₀H, u₁H, hΛH, fun w => ?_⟩,
        fun w => ?_⟩, rfl⟩
    · obtain ⟨ω, m, hωm, hcG⟩ := hw w
      exact ⟨ω, m, hωm, map_mul_inv_mul_eq dt₀ _ _ (cG₀ w) m (s₀ w) hcG⟩
    · obtain ⟨ω, m, hωm, hcH⟩ := hwH w
      exact ⟨ω, m, hωm, map_mul_inv_mul_eq dt₀ _ _ (cH₀ w) m (sH w) hcH⟩
    · exact map_mul_eq_map_mul_mul dt₀ (aG w) (aH w) (cc₀ w) (cG₀ w) (cH₀ w) (hrel w)
  have e1 := hA F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG
    { c' with
      aData := aData₀, chi := chi₀, weilChi := weilChi₀, sT := sT₀,
      rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
      dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } c'.aData hreg hc₀ hc₁
  have e2 := hX F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG
    { c' with
      chi := chi₀, weilChi := weilChi₀, sT := sT₀,
      rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
      dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } c'.chi c'.weilChi hreg hc₁ hc₂
  have e3 := hS F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hdata γH γG
    { c' with
      sT := sT₀, rootDatum := rd₀, base := b₀, rootDatumH := rdH₀, baseH := bH₀,
      dualTorus := dt₀, rootHom := rh₀, rootHomH := rhH₀ } c'.sT
    c'.rootDatum c'.base c'.rootDatumH c'.baseH c'.dualTorus c'.rootHom c'.rootHomH hreg hc₂ hc'
  exact heq.symm.trans (e1.trans (e2.trans e3))

end Langlands.Endoscopy.TransferFactor
