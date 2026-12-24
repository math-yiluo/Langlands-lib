import Langlands.Endoscopy.TransferFactor.WeilSplittingChange
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.ChoiceReindex
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingTransport
import Langlands.Endoscopy.TransferFactor.SplittingConjugation

/-! # The splitting step of Langlands–Shelstad Theorem 3.7.A from conjugators (Weil-type data)

Proof of `Weil.DeltaZeroSplittingChangeReductionStatement`: for the fixed data of
`Weil.IsQuasiSplitTransferData`, the uniqueness of the value of `Δ_III₂`, the cocycle class
statement for `a` and the existence of conjugators between the Γ-splittings of admissible choices
(`Weil.SplittingChangeConjugatorStatement`) imply `Weil.DeltaZeroSplittingChangeStatement`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

section Conjugator

variable {W : Type*} [Group W] {Γ : Type*} [Group Γ] {q : W →* Γ} {n : ℕ}
  {grp : Subgroup (ComplexGL n × W)} {I : Type*} [Fintype I]
  {X : Type*} [AddCommGroup X] {Y : Type*} [AddCommGroup Y]
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {P : RootPairing I ℤ X Y}
  {b b' : P.Base} {χ : X → W → ℂˣ} {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x x' : I → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}

/-- Langlands–Shelstad (2.6.1): an element `g` of the dual group commuting with the section `s`
and carrying the Γ-splitting `(j, b, x, s)` to `(Int g ∘ j, b, Int g ∘ x, s)` (same base) is a
conjugator, with `gc = 1`. -/
theorem isSplittingChangeConjugator_of_conj {g : ComplexGL n}
    (hg : ((g, 1) : ComplexGL n × W) ∈ grp) (hj : ∀ t, j' t = g * j t * g⁻¹)
    (hx : ∀ i ∈ b.support, ∀ c, x' i c = g * x i c * g⁻¹) (hs : ∀ w, g * s w = s w * g) :
    IsSplittingChangeConjugator grp P b b ρX ρY q χ j j' x x' s g (fun _ => 1) := by
  refine ⟨hg, fun t => (hj t).symm, fun w ω m hm => ⟨ω, g * m * g⁻¹, hm.conj hg hj hx hs, ?_⟩,
    fun Λ S v₀ v₁ hch => ⟨Λ, S, v₀, v₁, 1, hch, fun w => ?_⟩⟩
  · have hs' : g * s w * g⁻¹ = s w := by rw [hs w]; group
    rw [map_one, one_mul]
    calc g * (m * s w) * g⁻¹ = g * m * g⁻¹ * (g * s w * g⁻¹) := by group
      _ = g * m * g⁻¹ * s w := by rw [hs']
  · have h1 : dualAct q ρY w (1 : Multiplicative Y →* ℂˣ) = 1 := by
      ext y
      simp [dualAct]
    rw [h1]
    ext y
    simp [MonoidHom.mul_apply, MonoidHom.one_apply]

/-- Langlands–Shelstad (2.6.1), (2.6.2): a conjugator from the Γ-splitting `(j, b, x, s)` to
`(j', b', x', s)` carries every χ-data embedding `ξ_T` (matrix part `cG`) for the old data, by
conjugation by an element `k` of the dual group with `Int k ∘ j = j'`, to a χ-data embedding for
the new data. -/
theorem IsSplittingChangeConjugator.exists_chiEmbedding {h : ComplexGL n}
    {gc : W → Multiplicative Y →* ℂˣ}
    (hconj : IsSplittingChangeConjugator grp P b b' ρX ρY q χ j j' x x' s h gc)
    (hsplit' : IsDualSplitting grp P b' j' x' s) {cG : W → ComplexGL n}
    (hcG : IsChiEmbedding grp P b ρX ρY q χ j x s cG) :
    ∃ k : ComplexGL n, ((k, 1) : ComplexGL n × W) ∈ grp ∧ (∀ t, j' t = k * j t * k⁻¹) ∧
      IsChiEmbedding grp P b' ρX ρY q χ j' x' s (fun w => k * cG w * k⁻¹) := by
  obtain ⟨hh, hj, htw, hgauge⟩ := hconj
  obtain ⟨t, ht⟩ := IsChiEmbedding.exists_conj_of_twistConj rfl hj htw hgauge hcG
  refine ⟨j' t * h, ?_, fun u => ?_, ht⟩
  · have := grp.mul_mem (hsplit'.torus_mem t) hh
    simpa using this
  · have hc : j' t * j' u = j' u * j' t :=
      (map_mul j' t u).symm.trans ((congrArg j' (mul_comm t u)).trans (map_mul j' u t))
    calc j' u = j' t * j' u * (j' t)⁻¹ := by rw [hc]; group
      _ = j' t * (h * j u * h⁻¹) * (j' t)⁻¹ := by rw [hj u]
      _ = j' t * h * j u * (j' t * h)⁻¹ := by group

end Conjugator

namespace Weil

universe u

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}

/-- Langlands–Shelstad §3.1: `s_T` is the image of `s` under `T̂ → Ĝ` and does not depend on the
`Ĥ`-conjugate used, so a change of `s_T`, the root data, the embedding `T̂ → Ĝ` and the root
homomorphisms between admissible choices leaves `s_T` unchanged. -/
theorem sT_eq_of_isQuasiSplitChoice
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {base : rootDatum.Base}
    {rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
        (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {baseH : rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH }) :
    sT = c.sT := by
  obtain ⟨hH, eH, hconj, hdual⟩ := hc.dualTorus_eq
  obtain ⟨hH', eH', hconj', hdual'⟩ := hc'.dualTorus_eq
  obtain ⟨xH, -, -, -, -, -, hL⟩ := hdata.dualH
  obtain ⟨v, -, -, -, -, cc, ⟨hsplit, -⟩, -⟩ := hc.deltaIIITwo
  have hsbar : jH (sT.comp (cocharacterTransport dH eH' c.embedding).toMultiplicative) = D.s :=
    (hdual' sT).symm.trans hc'.sT
  have hker := apply_corootSpan_eq_one D q hL.1 hsbar
  have hξ : ∀ ξ : cocharacterLattice dH.toSplitPinning.torus,
      sT (Multiplicative.ofAdd (cocharacterTransport dH eH c.embedding ξ)) =
        sT (Multiplicative.ofAdd (cocharacterTransport dH eH' c.embedding ξ)) := by
    intro ξ
    have hm := sub_mem_corootSpan_of_isConjugatingIso dH hconj' hconj ξ
    rw [← cocharacterTransport_trans dH eH' eH c.embedding ξ]
    have h1 := hker _ hm
    rw [← sub_add_cancel (ξ ≫ (eH ≪≫ eH'.symm).hom) ξ, map_add, ofAdd_add, map_mul]
    rw [show sT (Multiplicative.ofAdd (cocharacterTransport dH eH' c.embedding
      (ξ ≫ (eH ≪≫ eH'.symm).hom - ξ))) = 1 from h1, one_mul]
  have key : c.dualTorus sT = c.dualTorus c.sT := by
    rw [hc.sT, hdual sT, ← hsbar]
    congr 1
    exact MonoidHom.ext fun ξ => hξ (Multiplicative.toAdd ξ)
  exact hsplit.injective key

/-- For a change of `s_T`, of the root data with their bases, of `T̂ → Ĝ` and of the root
homomorphisms between admissible choices, `Δ_I`, `Δ_II`, `Δ_III₁` and `Δ_IV` are unchanged, so
`Δ_0` is unchanged as soon as `Δ_III₂` is. -/
theorem deltaZero_splittingChange_eq_of_deltaIIITwo_eq (v : AbsoluteValue F ℝ)
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {base : rootDatum.Base}
    {rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
        (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {baseH : rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH })
    (h3 : deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      deltaIIITwo D rootDatum base rootDatumH baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi dualTorus rootHom rootHomH s₀ sH) :
    deltaZero D q a₀ dsc pair s₀ sH v γG c =
      deltaZero D q a₀ dsc pair s₀ sH v γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } := by
  have hs := sT_eq_of_isQuasiSplitChoice hdata hc hc'
  subst hs
  unfold deltaZero
  rw [h3]
  rfl

/-- The cancellation step for `Δ_III₂` (Langlands–Shelstad (2.6.1), (2.6.2) and §3.5): if the
χ-data embeddings `ξ_T`, `ξ_{T_H}` of admissible choices `c` (matrix parts `cG`, `cH`, cocycle `a`)
are carried to χ-data embeddings for the changed Γ-splittings by fixed elements `k`, `kH` of the
dual group that carry `T̂ → Ĝ` of `c` to the new one, then `Δ_III₂` is unchanged. Uses the
uniqueness of the value of `Δ_III₂` and the cocycle property of `a`. -/
theorem deltaIIITwo_splittingChange_eq_of_conj
    (hval : DeltaIIITwoChoiceValueEqStatement.{u})
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {base : rootDatum.Base}
    {rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
        (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {baseH : rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n}
    (hsr : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH })
    {a : W → Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {cG cH cG' cH' : W → ComplexGL L.n} {k kH : ComplexGL L.n}
    (hG : IsChiEmbedding L.group c.rootDatum c.base
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus c.rootHom s₀ cG)
    (hH : IsChiEmbedding D.group c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus c.rootHomH sH
      cH)
    (hG' : IsChiEmbedding L.group rootDatum base
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi dualTorus rootHom s₀ cG')
    (hH' : IsChiEmbedding D.group rootDatumH baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi dualTorus rootHomH sH cH')
    (ha : ∀ w, cH w = c.dualTorus (a w) * cG w)
    (hacoc : IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus) a)
    (hk : ((k, 1) : ComplexGL L.n × W) ∈ L.group) (hkH : ((kH, 1) : ComplexGL L.n × W) ∈ L.group)
    (hj : ∀ t, dualTorus t = k * c.dualTorus t * k⁻¹)
    (hjH : ∀ t, dualTorus t = kH * c.dualTorus t * kH⁻¹)
    (hcG : ∀ w, cG' w = k * cG w * k⁻¹) (hcH : ∀ w, cH' w = kH * cH w * kH⁻¹) :
    deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      deltaIIITwo D rootDatum base rootDatumH baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi dualTorus rootHom rootHomH s₀ sH := by
  obtain ⟨-, hgal, hgalH, hsub, hpair, -, ⟨hsplit, hsplitH, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨-, hgal', hgalH', hsub', hpair', -, ⟨hsplit', hsplitH', -⟩, -⟩ := hc'.deltaIIITwo
  have hcoc : IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
      c.rootHom c.rootHomH s₀ sH a := ⟨hsplit, hsplitH, cG, cH, hG, hH, ha⟩
  obtain ⟨t, hcoc'⟩ := exists_isDeltaIIITwoCocycle_of_conj q
    (cocharacterLattice.galoisRepresentation F K c.torus)
    (characterLattice.galoisRepresentation F K c.torus) D hsplit hsplit' hsplitH' hG hG' hH' ha
    hk hkH hj hjH hcG hcH
  have h1 := hval F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hsr hc _
    ⟨hgal, hgalH, hsub, hpair, a, hcoc, rfl⟩
  have h2 : deltaIIITwo D rootDatum base rootDatumH baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi dualTorus rootHom rootHomH s₀ sH =
      pair c.torus (fun w => a w * (dualAct q
        (cocharacterLattice.galoisRepresentation F K c.torus) w t * t⁻¹))
        (Abelianization.of c.image) :=
    hval F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG _ hsr hc' _
      ⟨hgal', hgalH', hsub', hpair', _, hcoc', rfl⟩
  rw [h1, h2]
  change _ = pair c.torus (a * fun w => dualAct q
    (cocharacterLattice.galoisRepresentation F K c.torus) w t * t⁻¹) _
  rw [hpair.map_mul _ _ hacoc (isDualCocycle_coboundary q _ t), MonoidHom.mul_apply,
    hpair.coboundary t, MonoidHom.one_apply, mul_one]

end Choice

/-- `Weil.DeltaZeroSplittingChangeReductionStatement`: Langlands–Shelstad Theorem 3.7.A,
splitting step, quasi-split `G`, for the fixed data of `Weil.IsQuasiSplitTransferData`, from the
uniqueness of the value of `Δ_III₂`, the cocycle property of `a` (first part of
`Weil.DeltaIIITwoChoiceCocycleClassStatement`) and the conjugators of
`Weil.SplittingChangeConjugatorStatement`. -/
theorem deltaZeroSplittingChangeReduction : DeltaZeroSplittingChangeReductionStatement.{u} := by
  intro hval hcls hconj F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH v hdata γH γG c sT rootDatum base rootDatumH baseH dualTorus rootHom rootHomH hsr hc
    hc'
  obtain ⟨base₂, baseH₂, rootHom₂, rootHomH₂, hc₂, hΔ⟩ := exists_reindexed_choice D q a₀ dsc dG dH
    ℓ pair art jH s₀ sH v hdata.reductive γH γG c sT rootDatum base rootDatumH baseH dualTorus
    rootHom rootHomH hc hc'
  rw [← hΔ]
  obtain ⟨⟨h, gc, hconjG⟩, ⟨hH, gcH, hconjH⟩⟩ := hconj F K W L aL D q G H a₀ dsc dG dH ℓ pair art
    jH s₀ sH hdata γH γG c sT base₂ baseH₂ dualTorus rootHom₂ rootHomH₂ hsr hc hc₂
  obtain ⟨-, -, -, -, -, a, ⟨hsplit, hsplitH, cG, cH, hG, hH, ha⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨-, -, -, -, -, -, ⟨hsplit', hsplitH', -⟩, -⟩ := hc₂.deltaIIITwo
  have hacoc := (hcls F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hsr
    hc).1 a ⟨hsplit, hsplitH, cG, cH, hG, hH, ha⟩
  obtain ⟨k, hk, hj, hG'⟩ := hconjG.exists_chiEmbedding hsplit' hG
  obtain ⟨kH, hkH, hjH, hH'⟩ := hconjH.exists_chiEmbedding hsplitH' hH
  exact deltaZero_splittingChange_eq_of_deltaIIITwo_eq v hdata hc hc₂
    (deltaIIITwo_splittingChange_eq_of_conj hval hdata hsr hc hc₂ hG hH hG' hH' ha hacoc hk
      (D.le hkH) hj hjH (fun _ => rfl) (fun _ => rfl))

end Weil

end Langlands.Endoscopy.TransferFactor
