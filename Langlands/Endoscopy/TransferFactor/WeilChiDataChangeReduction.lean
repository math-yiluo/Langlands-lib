import Langlands.Endoscopy.TransferFactor.ChiDataChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # The χ-data step of Langlands–Shelstad Theorem 3.7.A for `Weil.IsQuasiSplitTransferData`

Langlands–Shelstad, *On the definition of transfer factors*, Lemmas 3.3.D and 3.5.A, for the data
of `Weil.IsQuasiSplitTransferData`: this module proves
`Weil.DeltaZeroChiDataChangeReductionStatement`, the implication
`Weil.DeltaIIITwoChoiceValueEqStatement → Weil.DeltaIIITwoChoiceCocycleClassStatement →
Weil.DeltaZeroChiDataChangeStatement`. The proof is that of
`deltaZeroChiDataChangeReduction` (module `Langlands.Endoscopy.TransferFactor.ChiDataChangeReduction`)
with the fields of the Weil structure in place of those of `IsQuasiSplitTransferData`: the
evaluation of orbit cochains uses the field `orbit` of `Toral.IsTorusCorrespondence` at the torus
`c.torus`, and the Galois orbits on the characters of `c.torus` are orbits of `W` by the field
`denseRange`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor

universe u

section Correspondence

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {W : Type u} [Group W]
  {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} {pair : TorusPairingFamily F K W}

/-- LS, proof of Lemma 3.5.A: for χ-data `χ, χ'` with Weil forms `χw, χw'`, the pairing of the
orbit cochain of `ζ = χw'/χw` at `α` with a point `γ ∈ T(F)` is the factor `chiChangeValue` of
`ζ_α = χ'_α/χ_α` at `α`, by the field `orbit` of
`Toral.IsTorusCorrespondence` (at a torus `T`). -/
theorem Toral.IsTorusCorrespondence.pair_orbitCochain_div
    (hcorr : Toral.IsTorusCorrespondence F K q art pair)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    {R : Finset (splitCharacters F K T)} {a : splitCharacters F K T → Kˣ}
    {χ χ' : splitCharacters F K T → Kˣ → ℂˣ} {χw χw' : splitCharacters F K T → W → ℂˣ}
    (ha : IsADatum (characterLattice.galoisRepresentation F K T) R a)
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) R χ)
    (hχ' : IsChiDatum (characterLattice.galoisRepresentation F K T) R χ')
    (hw : ∀ α ∈ R, ∀ w ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α,
      χw α w = χ α (art (plusStabilizer q (characterLattice.galoisRepresentation F K T) α) w))
    (hw' : ∀ α ∈ R, ∀ w ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α,
      χw' α w = χ' α (art (plusStabilizer q (characterLattice.galoisRepresentation F K T) α) w))
    (hW : IsWeilChiDatum q (characterLattice.galoisRepresentation F K T) R χw)
    (hW' : IsWeilChiDatum q (characterLattice.galoisRepresentation F K T) R χw')
    {α : splitCharacters F K T} (hα : α ∈ R) {S : Finset W} {v₀ v₁ : W}
    (hS : IsRightTransversalIn (pmStabilizer q (characterLattice.galoisRepresentation F K T) α)
      Set.univ (S : Set W))
    (hv₀ : v₀ ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α)
    (hv : IsRightTransversalIn (plusStabilizer q (characterLattice.galoisRepresentation F K T) α)
      (pmStabilizer q (characterLattice.galoisRepresentation F K T) α) {v₀, v₁})
    (γT : affinePoints T.toGrp (CommAlgCat.of F F)) :
    pair T (orbitCochain q (characterLattice.galoisRepresentation F K T)
        (latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
        (fun β w => χw' β w / χw β w) α S v₀ v₁) (Abelianization.of γT) =
      chiChangeValue (characterLattice.galoisRepresentation F K T) a
        (fun β y => χ' β y / χ β y) (pointValues F K T γT) α := by
  have hγ := isRationalPoint_pointValues F K T γT
  have hcoc : IsDualCocycle q (cocharacterLattice.galoisRepresentation F K T)
      (orbitCochain q (characterLattice.galoisRepresentation F K T)
        (latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
        (fun β w => χw' β w / χw β w) α S v₀ v₁) :=
    orbitCochain_isDualCocycle q _ _ _
      (fun σ x y => latticePairing_galoisRepresentation F K T σ x y)
      (isChiQuotientAt_div hW hW' hα) hS hv₀ hv
  have h := hcorr.orbit T hT α S v₀ v₁ (fun β w => χw' β w / χw β w) (fun y => χ' α y / χ α y)
    hS hv₀ hv (fun x hx y hy => chiDatum_div_map_mul hχ hχ' hα hx hy)
    (fun w hw0 => by simp only [hw α hα w hw0, hw' α hα w hw0]) hcoc γT
  unfold chiChangeValue
  by_cases hs : IsSymmetric (characterLattice.galoisRepresentation F K T) α
  · obtain ⟨τ, hτ⟩ := hs
    have hs' : IsSymmetric (characterLattice.galoisRepresentation F K T) α := ⟨τ, hτ⟩
    simp only [hs', ↓reduceIte]
    exact h.2 hs' (fun x hx => chiDatum_div_eq_one hχ hχ' hα hs' hx) _
      (rootArgumentUnit_mem ha hγ hα) τ hτ (rootValue_eq_div_rootArgumentUnit ha hγ hα hτ)
  · simp only [hs, ↓reduceIte]
    exact h.1 hs


end Correspondence

namespace Weil

open Classical in
/-- Langlands–Shelstad's χ-data step of Theorem 3.7.A (Lemmas 3.3.D and 3.5.A), for the data of
`Weil.IsQuasiSplitTransferData`. Replacing the χ-data `χ` by `χ'` multiplies `Δ_II` by
`U = ∏ (χ'/χ)_α(·)` over the `α ∈ Λ` outside `H` (`deltaII_chiChange`, whose orbit hypothesis
comes from the field `denseRange`; both factors are `0` if `α(γ) = 1` for a root `α` outside `H`).
It multiplies `Δ_III₂` by `U⁻¹`: the cocycle `a` of LS §3.5 for `χ` becomes `z_H · a · z_G⁻¹`
(`IsDeltaIIITwoCocycle.chiChange`, LS (2.6.3)), the value for `χ'` is `⟨z_H · a · z_G⁻¹, γ⟩` by
`Weil.DeltaIIITwoChoiceValueEqStatement`, `a` is a 1-cocycle by
`Weil.DeltaIIITwoChoiceCocycleClassStatement`, and `⟨z_G, γ⟩ = U ⟨z_H, γ⟩` by the field `orbit` of
`Toral.IsTorusCorrespondence` at the torus `c.torus`. `Δ_I`, `Δ_III₁` and `Δ_IV` do not involve the
χ-data. -/
theorem deltaZeroChiDataChangeReduction : Weil.DeltaZeroChiDataChangeReductionStatement.{u} := by
  unfold Weil.DeltaZeroChiDataChangeReductionStatement Weil.DeltaZeroChiDataChangeStatement
  intro hval hcoc F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH v hdata γH γG c chi weilChi hreg hc hc'
  -- The roots of `T` in `G` and those coming from `H`.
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
  have hRHgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      characterLattice.galoisRepresentation F K c.torus σ α ∈
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding :=
    fun σ _ hα => rootFinsetFrom_galois hfin σ hα
  have hRH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding ⊆ rootFinset K c.inclusion :=
    fun _ hα => (Finset.mem_filter.1 hα).1
  have hPR : pairingRootFinset c.rootDatum = rootFinset K c.inclusion := by
    ext α
    rw [mem_rootFinset hfin, ← hroots]
    simp [pairingRootFinset]
  have hPRH : pairingRootFinset c.rootDatumH =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    ext α
    rw [← Finset.mem_coe (s := rootFinsetFrom K c.inclusion c.inclusionH c.embedding),
      ← hc.rootsH]
    simp [pairingRootFinset]
  have hγ : IsRationalPoint (characterLattice.galoisRepresentation F K c.torus)
      (pointValues F K c.torus c.image) := isRationalPoint_pointValues F K c.torus c.image
  -- `Δ_III₂` for `χ`: a cocycle `a` with `Δ_III₂ = ⟨a, γ⟩`; `a` is a 1-cocycle.
  obtain ⟨hgp, hgpH, hsub, hpair, a, ha, hva⟩ :=
    isDeltaIIITwoValue_deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH
      hc.deltaIIITwo
  have hacoc := (hcoc F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg
    hc).1 a ha
  obtain ⟨-, -, _, _, hG, hH, -⟩ := id ha
  obtain ⟨hWG, -⟩ := hG
  obtain ⟨hWH, -⟩ := hH
  -- The Weil forms of `χ'` are Weil-side χ-data, by the admissibility of the choices for `χ'`.
  obtain ⟨_, -, -, -, -, _, ha', -⟩ := hc'.deltaIIITwo
  obtain ⟨-, -, _, _, hG', hH', -⟩ := ha'
  obtain ⟨hW'G₀, -⟩ := hG'
  obtain ⟨hW'H₀, -⟩ := hH'
  have hW'G : IsWeilChiDatum q (characterLattice.galoisRepresentation F K c.torus)
      (pairingRootFinset c.rootDatum) weilChi := hW'G₀
  have hW'H : IsWeilChiDatum q (characterLattice.galoisRepresentation F K c.torus)
      (pairingRootFinset c.rootDatumH) weilChi := hW'H₀
  -- LS (2.6.3): the cocycle `z_H · a · z_G⁻¹` for `χ'`, and its value.
  obtain ⟨Λ, S, v₀, v₁, ΛH, SH, v₀H, v₁H, hΛ, hΛH, ha''⟩ :=
    IsDeltaIIITwoCocycle.chiChange D ha hW'G hW'H
  have hIII : deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      pair c.torus _ (Abelianization.of c.image) :=
    hval F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
      { c with chi := chi, weilChi := weilChi } hreg hc' _ ⟨hgp, hgpH, hsub, hpair, _, ha'', rfl⟩
  rw [hPR] at hWG hW'G hΛ
  rw [hPRH] at hWH hW'H hΛH
  -- The orbit cochains are 1-cocycles.
  have hZG : ∀ α ∈ Λ, IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus)
      (orbitCochain q (characterLattice.galoisRepresentation F K c.torus)
        c.rootDatum.toLinearMap (fun β w => weilChi β w / c.weilChi β w) α (S α) (v₀ α)
        (v₁ α)) := fun α hα =>
    orbitCochain_isDualCocycle q _ _ _ hgp.pairing
      (isChiQuotientAt_div hWG hW'G (hΛ.subset hα)) (hΛ.transversal α hα) (hΛ.v₀_mem α hα)
      (hΛ.pm_transversal α hα)
  have hZH : ∀ α ∈ ΛH, IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus)
      (orbitCochain q (characterLattice.galoisRepresentation F K c.torus)
        c.rootDatumH.toLinearMap (fun β w => weilChi β w / c.weilChi β w) α (SH α) (v₀H α)
        (v₁H α)) := fun α hα =>
    orbitCochain_isDualCocycle q _ _ _ hgpH.pairing
      (isChiQuotientAt_div hWH hW'H (hΛH.subset hα)) (hΛH.transversal α hα)
      (hΛH.v₀_mem α hα) (hΛH.pm_transversal α hα)
  -- The factors of LS Lemma 3.5.A, and the pairings of the orbit cochains with `γ`.
  obtain ⟨V, hV⟩ : ∃ V : splitCharacters F K c.torus → ℂˣ,
      V = chiChangeValue (characterLattice.galoisRepresentation F K c.torus) c.aData
        (fun β y => chi β y / c.chi β y) (pointValues F K c.torus c.image) := ⟨_, rfl⟩
  have hpG : ∀ α ∈ Λ, pair c.torus (orbitCochain q
      (characterLattice.galoisRepresentation F K c.torus) c.rootDatum.toLinearMap
        (fun β w => weilChi β w / c.weilChi β w) α (S α) (v₀ α) (v₁ α))
        (Abelianization.of c.image) = V α := by
    intro α hα
    rw [hV, hc.rootDatum.1]
    exact hdata.correspondence.pair_orbitCochain_div c.torus c.isMaximal.1
      hc.aDatum hc.chiDatum hc'.chiDatum
      hc.chi_weilChi hc'.chi_weilChi hWG hW'G (hΛ.subset hα) (hΛ.transversal α hα)
      (hΛ.v₀_mem α hα) (hΛ.pm_transversal α hα) c.image
  have hpH : ∀ α ∈ ΛH, pair c.torus (orbitCochain q
      (characterLattice.galoisRepresentation F K c.torus) c.rootDatumH.toLinearMap
        (fun β w => weilChi β w / c.weilChi β w) α (SH α) (v₀H α) (v₁H α))
        (Abelianization.of c.image) = V α := by
    intro α hα
    rw [hV, hsub.pairing, hc.rootDatum.1]
    exact hdata.correspondence.pair_orbitCochain_div c.torus c.isMaximal.1
      hc.aDatum hc.chiDatum hc'.chiDatum
      hc.chi_weilChi hc'.chi_weilChi hWG hW'G (hRH (hΛH.subset hα))
      (hΛH.transversal α hα) (hΛH.v₀_mem α hα) (hΛH.pm_transversal α hα) c.image
  -- The roots of `Λ` from `H` contribute `⟨z_H, γ⟩`.
  have hVc : ∀ α ∈ rootFinset K c.inclusion, ∀ β,
      IsPMConj q (characterLattice.galoisRepresentation F K c.torus) β α → V β = V α := by
    intro α hα β h
    rw [hV]
    exact chiChangeValue_of_isPMConj hc.aDatum hc.chiDatum hc'.chiDatum hγ hRgal hα h
  have hsplit : ∏ α ∈ Λ, V α = (∏ α ∈ ΛH, V α) *
      ∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α := by
    rw [← Finset.prod_filter_mul_prod_filter_not Λ
        (· ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding) V,
      hΛ.prod_filter_mem_eq hΛH hRH (fun w => hRHgal (q w)) hRHneg V hVc]
  -- LS Lemma 3.5.A: `Δ_III₂` is multiplied by `U⁻¹`.
  have key₃ : ∀ x y z : ℂˣ, x * y * (x * z)⁻¹ = y * z⁻¹ := fun x y z => by
    rw [mul_inv, mul_comm x y, mul_assoc, mul_inv_cancel_left]
  have hIII' : (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) =
      (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) *
      (((∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α)⁻¹ : ℂˣ) :
        ℂ) := by
    rw [hIII, hva, hpair.map_mul _ _ ((isDualCocycle_prod ΛH hZH).mul hacoc)
        (isDualCocycle_prod Λ hZG).inv,
      hpair.map_mul _ _ (isDualCocycle_prod ΛH hZH) hacoc,
      hpair.map_inv (isDualCocycle_prod Λ hZG),
      hpair.map_prod ΛH hZH, hpair.map_prod Λ hZG, MonoidHom.mul_apply, MonoidHom.mul_apply,
      MonoidHom.inv_apply, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
      Finset.prod_congr rfl hpG, Finset.prod_congr rfl hpH, hsplit, ← Units.val_mul, key₃]
  -- LS Lemma 3.3.D, and the conclusion.
  by_cases h0 : ∃ β ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      rootArgument c.aData (pointValues F K c.torus c.image) β = 0
  · obtain ⟨β, hβ, h⟩ := h0
    have e₁ : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point = 0 :=
      deltaII_eq_zero hc.aDatum hγ c.chi hβ h
    have e₂ : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData chi c.point = 0 :=
      deltaII_eq_zero hc.aDatum hγ chi hβ h
    have key₀ : ∀ A B B' C E E' Z : ℂ, B = 0 → B' = 0 →
        A * B * C * E * Z = A * B' * C * E' * Z := by
      intro A B B' C E E' Z hB hB'
      rw [hB, hB']
      simp
    simp only [deltaZero]
    exact key₀ _ _ _ _ _ _ _ e₁ e₂
  · have h0' : ∀ β ∈ rootFinset K c.inclusion \
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
        rootArgument c.aData (pointValues F K c.torus c.image) β ≠ 0 :=
      fun β hβ h => h0 ⟨β, hβ, h⟩
    have hII' : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData chi c.point =
        deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
          ((∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α : ℂˣ) :
            ℂ) := by
      rw [hV]
      exact deltaII_chiChange
        (fun σ β => characterLattice.exists_galoisRepresentation_eq_of_denseRange
          hdata.denseRange c.torus c.isMaximal.1 σ β)
        hc.aDatum hc.chiDatum hc'.chiDatum hγ hΛ hRneg hRHgal hRHneg h0'
    have key : ∀ A B B' C E E' Z x y : ℂ, x * y = 1 → B' = B * x → E' = E * y →
        A * B * C * E * Z = A * B' * C * E' * Z := by
      intro A B B' C E E' Z x y h hB hE
      rw [hB, hE]
      linear_combination (-(A * B * C * E * Z)) * h
    simp only [deltaZero]
    exact key _ _ _ _ _ _ _ _ _ (Units.mul_inv _) hII' hIII'


end Weil

end Langlands.Endoscopy.TransferFactor
