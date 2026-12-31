import Langlands.Endoscopy.TransferFactor.ArchTorusComparison

/-! # Comparison of the splittings and dual embeddings -/

noncomputable section

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Multiplicative Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u v w x y z

namespace Weil

/-- Coherence of the χ-data embeddings on both sides at admissible choices gives the cocycle
property and class of `a` and the uniqueness of the value of `Δ_III₂`. -/
theorem deltaIIITwoFromCoherence : DeltaIIITwoFromCoherenceStatement.{u} := by
  intro hcoh
  refine ⟨?_, ?_⟩
  · intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
      hdata γH γG c hreg hc
    obtain ⟨hG, hH⟩ := hcoh F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c
      hreg hc
    exact ⟨fun a ha => isDualCocycle_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a ha,
      fun a₁ a₂ h₁ h₂ => exists_coboundary_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a₁ a₂
        h₁ h₂⟩
  · intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
      hdata γH γG c hreg hc v hv
    obtain ⟨hG, hH⟩ := hcoh F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c
      hreg hc
    exact deltaIIITwo_eq_of_cocycleClass D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun a ha => isDualCocycle_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a ha)
      (fun a₁ a₂ h₁ h₂ => exists_coboundary_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a₁ a₂
        h₁ h₂) hv

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u v w x

namespace Weil

/-- Langlands–Shelstad §§2.1, 2.5–2.6, data of `TransferFactor.Weil.IsQuasiSplitTransferData`: the coherence of
the χ-data embeddings on both sides. The Galois compatibility of the root pairings and the
Γ-splittings come from the `Δ_III₂` field of the admissible choices; `DualTits.SimpleLifts`
comes from the pinned dual groups (`simpleLifts_of_pinnedDualGroup`), rigidity from
`isDualTitsRigid_of_simpleLifts`; multiplicativity is `chiEmbeddingMultiplicative` and conjugacy
is `chiEmbeddingConjugacy`. -/
theorem deltaIIITwoChoiceCoherenceFromPinned :
    DeltaIIITwoChoiceCoherenceFromPinnedStatement.{u} := by
  intro hChange hE hU hB hPin F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨⟨hRed, Ĝc, hjG, hxG⟩, hRedH, hH, Ĥc, hjH, hxH⟩ :=
    hPin F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨_, hP, hPH, -, -, _, ⟨hS, hSH, -⟩, -⟩ := hc.deltaIIITwo
  have := hRed
  have := hRedH
  have hSL : DualTits.SimpleLifts L.group c.base c.dualTorus c.rootHom :=
    simpleLifts_of_pinnedDualGroup hE hU hB Ĝc hjG hxG
  have hSLH : DualTits.SimpleLifts D.group c.baseH c.dualTorus c.rootHomH :=
    simpleLifts_of_pinnedDualGroup (L := ⟨L.n, D.group, hH⟩) hE hU hB Ĥc hjH hxH
  have hRig := isDualTitsRigid_of_simpleLifts hSL hS.injective
  have hRigH := isDualTitsRigid_of_simpleLifts hSLH hSH.injective
  exact ⟨⟨fun e he => chiEmbeddingMultiplicative L.group c.rootDatum c.base _ _ q c.weilChi
      c.dualTorus c.rootHom s₀ hP hS hSL e he,
    fun e e' he he' => chiEmbeddingConjugacy hChange L.group c.rootDatum c.base _ _ q c.weilChi
      c.dualTorus c.rootHom s₀ hP hS hRig e e' he he'⟩,
    ⟨fun e he => chiEmbeddingMultiplicative D.group c.rootDatumH c.baseH _ _ q c.weilChi
      c.dualTorus c.rootHomH sH hPH hSH hSLH e he,
    fun e e' he he' => chiEmbeddingConjugacy hChange D.group c.rootDatumH c.baseH _ _ q c.weilChi
      c.dualTorus c.rootHomH sH hPH hSH hRigH e e' he he'⟩⟩

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.1, data of `TransferFactor.Weil.IsQuasiSplitTransferData`: the Tits facts at
admissible choices on both sides. Reducedness and the pinned dual groups `Ĝ_c`, `Ĥ_c` come from
`DeltaIIITwoChoicePinnedStatement`; `DualTits.SimpleLifts` comes from them by
`simpleLifts_of_pinnedDualGroup`; rigidity is `isDualTitsRigid_of_simpleLifts`, with the
injectivity of `c.dualTorus` given by the dual splittings (`IsDualSplitting`) in the `Δ_III₂`
field of the choices. -/
theorem deltaIIITwoChoiceTitsFromPinned : DeltaIIITwoChoiceTitsFromPinnedStatement.{u} := by
  intro hE hU hB hPin F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨⟨hRed, Ĝc, hjG, hxG⟩, hRedH, hH, Ĥc, hjH, hxH⟩ :=
    hPin F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨_, -, -, -, -, _, ⟨hS, hSH, -⟩, -⟩ := hc.deltaIIITwo
  have := hRed
  have := hRedH
  have hSL : DualTits.SimpleLifts L.group c.base c.dualTorus c.rootHom :=
    simpleLifts_of_pinnedDualGroup hE hU hB Ĝc hjG hxG
  have hSLH : DualTits.SimpleLifts D.group c.baseH c.dualTorus c.rootHomH :=
    simpleLifts_of_pinnedDualGroup (L := ⟨L.n, D.group, hH⟩) hE hU hB Ĥc hjH hxH
  exact ⟨⟨hRed, hSL, isDualTitsRigid_of_simpleLifts hSL hS.injective⟩,
    hRedH, hSLH, isDualTitsRigid_of_simpleLifts hSLH hSH.injective⟩

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

local instance choiceReindexBaseChangeAffine {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)

/-- A root datum of `(G_K, T_K)` is the root datum of an admissible choice reindexed along a
bijection of the roots matching roots and coroots (Milne, Theorem 21.11). -/
theorem exists_rootDatum_reindex (hG : IsConnectedReductive G)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (P' : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (hP' : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) P') :
    ∃ π : rootFinset K c.inclusion ≃ rootFinset K c.inclusion,
      P'.toLinearMap = c.rootDatum.toLinearMap ∧ (∀ i, P'.root (π i) = c.rootDatum.root i) ∧
        ∀ i, P'.coroot (π i) = c.rootDatum.coroot i := by
  have : Smooth G.X.hom := hG.smooth
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) c.torus
    c.isMaximal.1
  obtain ⟨π, hr, hcr⟩ := rootDatumUniqueness K _ dG.isConnectedReductive _ hT _ hiK _ _
    c.rootDatum P' hc.rootDatum hP'
  exact ⟨π, hP'.1.trans hc.rootDatum.1.symm, congrFun hr, congrFun hcr⟩

variable (v : AbsoluteValue F ℝ)

/-- If `c` and the choices `c'` obtained from `c` by replacing `s_T`, the root data with their
bases, the embedding `T̂ → Ĝ` and the simple root homomorphisms are both admissible, then `c'`
can be reindexed to the root data `c.rootDatum`, `c.rootDatumH` of `c`: the reindexed choices are
admissible and have the same `Δ_0` as `c'`. -/
theorem exists_reindexed_choice (hG : IsConnectedReductive G)
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H)
    (sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ)
    (rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (base : rootDatum.Base)
    (rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
      (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (baseH : rootDatumH.Base)
    (dualTorus : (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
        ComplexGL L.n)
    (rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n)
    (rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
      Multiplicative ℂ →* ComplexGL L.n)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c with
        sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
        baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH }) :
    ∃ (base₂ : c.rootDatum.Base) (baseH₂ : c.rootDatumH.Base)
      (rootHom₂ : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n)
      (rootHomH₂ : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n),
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
          { c with
            sT := sT, base := base₂, baseH := baseH₂, dualTorus := dualTorus,
            rootHom := rootHom₂, rootHomH := rootHomH₂ } ∧
        deltaZero D q a₀ dsc pair s₀ sH v γG
            { c with
              sT := sT, base := base₂, baseH := baseH₂, dualTorus := dualTorus,
              rootHom := rootHom₂, rootHomH := rootHomH₂ } =
          deltaZero D q a₀ dsc pair s₀ sH v γG
            { c with
              sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
              baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
              rootHomH := rootHomH } := by
  obtain ⟨π, hpair, hroot, hcoroot⟩ :=
    exists_rootDatum_reindex D q a₀ dsc dG dH ℓ pair art jH s₀ sH hG hc rootDatum hc'.rootDatum
  obtain ⟨πH, hpairH, hrootH, hcorootH⟩ := exists_subpairing_reindex hpair hroot hcoroot
    hc.rootSubpairing hc'.rootSubpairing (hc'.rootsH.trans hc.rootsH.symm)
  obtain ⟨base₂, hb⟩ := exists_base_reindex hroot hcoroot base
  obtain ⟨baseH₂, hbH⟩ := exists_base_reindex hrootH hcorootH baseH
  refine ⟨base₂, baseH₂, fun i => rootHom (π i), fun i => rootHomH (πH i), ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hc'.deltaIIITwo
    exact { hc' with
      rootDatum := hc.rootDatum
      rootSubpairing := hc.rootSubpairing
      rootsH := hc.rootsH
      deltaIIITwo := ⟨w, (isDeltaIIITwoValue_reindex_iff D _ _ q hpair hroot hcoroot hb hpairH
        hrootH hcorootH hbH _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) s₀ sH w).1 hw⟩ }
  · unfold deltaZero
    dsimp only
    rw [deltaIIITwo_reindex D _ _ q hpair hroot hcoroot hb hpairH hrootH hcorootH hbH _ _ _ _
      (fun _ _ => rfl) (fun _ _ => rfl) s₀ sH]
    rfl

end Factor

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

namespace Weil

universe u

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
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

/-- In Langlands–Shelstad §3.1 the dual embedding `T̂ → Ĝ` sends `s_T` to `s`.
For a fixed admissible embedding `T_H → T`, the preimage `s_T` is unchanged when the
auxiliary root data, bases, dual embedding and root homomorphisms vary. -/
theorem sT_eq_of_isQuasiSplitChoice
    (hdata : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
    (hdata : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    (hval : DeltaIIITwoChoiceValueEqStatement.{u})
    (hdata : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
splitting step, quasi-split `G`, for the fixed data of `TransferFactor.Weil.IsQuasiSplitTransferData`, from the
uniqueness of the value of `Δ_III₂`, the cocycle property of `a` (first part of
`Weil.DeltaIIITwoChoiceCocycleClassStatement`) and the conjugators of
`Weil.SplittingChangeConjugatorStatement`. -/
theorem deltaZeroSplittingChangeReduction : DeltaZeroSplittingChangeReductionStatement.{u} := by
  intro hval hcls hconj F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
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

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- `Weil.SplittingChangeConjugatorOfTransportStatement`: transports of pinnings between the
Γ-splittings of admissible choices give conjugators between them, on the side of `ᴸG` and on the
side of `𝓗`. -/
theorem splittingChangeConjugatorOfTransport :
    SplittingChangeConjugatorOfTransportStatement.{u} := by
  intro htr F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hdata γH γG c sT base baseH dualTorus rootHom rootHomH hsr hc hc'
  obtain ⟨⟨_, δ, g, ω, H₁, H₁', ht, hs⟩, ⟨_, δH, gH, ωH, H₂, H₂', htH, hsH⟩⟩ :=
    htr F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c sT base baseH
      dualTorus rootHom rootHomH hsr hc hc'
  obtain ⟨-, hgal, hgalH, -⟩ := hc.deltaIIITwo
  exact ⟨⟨_, _, isSplittingChangeConjugator_of_twistData hgal H₁ H₁' ht hs c.weilChi⟩,
    ⟨_, _, isSplittingChangeConjugator_of_twistData hgalH H₂ H₂' htH hsH c.weilChi⟩⟩

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §§1.3, 2.6, data of `TransferFactor.Weil.IsQuasiSplitTransferData`: the splittings of
admissible choices are realized by pinned dual groups. The pinned dual groups `Ĝ`, `Ĥ` of the
fields `dualG`, `dualH` of the data, the equivalences of `DeltaIIITwoChoiceRootDatumStatement`
(with `IsCompatibleDualTori` to pass from `jH ∘ ℓ^*` to `jG`) and the dual splittings of the
`Δ_III₂` field of the choices are the inputs of `Cover.PinnedDualGroup.RepinStatement`. -/
theorem deltaIIITwoChoicePinnedFromRepin : DeltaIIITwoChoicePinnedFromRepinStatement.{u} := by
  intro hRepin hRD F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨⟨eG, hG⟩, eH, hH'⟩ :=
    hRD F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨jG, x₀, Ĝ, -, hjG, -, -, hcompat⟩ := hData.dualG
  obtain ⟨xH, hH, Ĥ, -, hjH, -, -⟩ := hData.dualH
  obtain ⟨_, -, -, -, -, _, ⟨hS, hSH, -⟩, -⟩ := hc.deltaIIITwo
  have hTG : ∀ t, c.dualTorus t =
      Ĝ.torusEmbedding (t.comp eG.weightMap.toAddMonoidHom.toMultiplicative) := by
    intro t
    have h := hcompat.torus (t.comp eG.weightMap.toAddMonoidHom.toMultiplicative)
    rw [hjG] at h
    rw [hG t]
    exact h
  have hTH : ∀ t, c.dualTorus t =
      Ĥ.torusEmbedding (t.comp eH.weightMap.toAddMonoidHom.toMultiplicative) := by
    intro t
    rw [hH' t, ← hjH]
    rfl
  obtain ⟨hRed, Ĝc, hGc, hxGc⟩ :=
    hRepin F K _ _ _ _ _ _ c.rootDatum c.base W L.toMatrixLGroup Ĝ eG c.dualTorus c.rootHom hTG
      (fun i hi => ⟨hS.root_hom i hi, hS.root_injective i hi⟩)
  obtain ⟨hRedH, Ĥc, hHc, hxHc⟩ :=
    hRepin F K _ _ _ _ _ _ c.rootDatumH c.baseH W ⟨L.n, D.group, hH⟩ Ĥ eH c.dualTorus c.rootHomH
      hTH (fun i hi => ⟨hSH.root_hom i hi, hSH.root_injective i hi⟩)
  exact ⟨⟨hRed, Ĝc, hGc, hxGc⟩, hRedH, hH, Ĥc, hHc, hxHc⟩

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

namespace Weil

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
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

/-- For the fixed data of `TransferFactor.Weil.IsQuasiSplitTransferData`, granted the existence of dual simple
Tits elements in pinned dual groups (`Cover.PinnedDualGroup.SimpleTitsExistsStatement`): if the
choices `c` and the choices obtained from `c` by replacing `s_T`, the bases, the embedding
`T̂ → Ĝ` and the simple root homomorphisms are both admissible, the two embeddings `T̂ → Ĝ` are
conjugate by an element of `Ĥ = 𝓗 ∩ Ĝ`. -/
theorem exists_conj_dualTorus_of_isQuasiSplitChoice
    (hE : Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u})
    (hD : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {base : c.rootDatum.Base} {baseH : c.rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
        ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
      Multiplicative ℂ →* ComplexGL L.n}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c with
        sT := sT, base := base, baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
        rootHomH := rootHomH }) :
    ∃ g : ComplexGL L.n, (g, (1 : W)) ∈ D.group ∧ ∀ t, dualTorus t = g * c.dualTorus t * g⁻¹ := by
  obtain ⟨xH, hH, Ĥ, -, hjH, hxH, -⟩ := hD.dualH
  obtain ⟨h, e, he, hdt⟩ := hc.dualTorus_eq
  obtain ⟨h', e', he', hdt'⟩ := hc'.dualTorus_eq
  have : dH.toSplitPinning.rootDatum.IsReduced := dH.toSplitPinning.isReduced
  have hx : ∀ a ∈ dH.toSplitPinning.base.support,
      IsDualRootHom D.group jH (dH.toSplitPinning.rootDatum.coroot a) (xH a) := by
    intro a ha
    rw [hjH, hxH]
    exact Ĥ.isDualRootHom ha
  have hE' : ∀ a ∈ dH.toSplitPinning.base.support,
      ∃ m, IsDualSimpleTitsElement D.group dH.toSplitPinning.rootDatum jH xH a m := by
    rw [hjH, hxH]
    exact hE F K _ _ _ _ W ⟨L.n, D.group, hH⟩ Ĥ
  obtain ⟨g, hg, hgt⟩ := exists_conj_comp_cocharacterTransport dH hx hE' he he' c.embedding
  exact ⟨g, hg, fun t => by rw [hdt' t, hdt t, hgt]⟩

end Choice

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

namespace Weil

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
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

theorem exists_twistData_pinningTransport
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    (hT : DeltaIIITwoChoiceTitsStatement.{u})
    (hS : Cover.PinnedDualGroup.SplittingConjugacyStatement.{u, u, u})
    (hE : Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u})
    (hR : RegularChoiceSplittingRealizationStatement.{u})
    (hD : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {base : c.rootDatum.Base} {baseH : c.rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
        ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
      Multiplicative ℂ →* ComplexGL L.n}
    (hreg : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c with
        sT := sT, base := base, baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
        rootHomH := rootHomH }) :
    (∃ (_ : c.rootDatum.IsReduced) (δ : (K ≃ₐ[F] K) →* RootPairing.Aut c.rootDatum)
        (g : ComplexGL L.n) (ω : c.rootDatum.weylGroup),
      DualTits.TwistData L.group c.rootDatum c.base
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q c.dualTorus c.rootHom s₀ ∧
        DualTits.TwistData L.group c.rootDatum base
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q dualTorus rootHom s₀ ∧
        Cover.CanonicalEmbedding.IsPinningTransport L.group c.rootDatum c.base base
          c.dualTorus dualTorus c.rootHom rootHom g ω ∧
        ∀ w, s₀ w = g * s₀ w * g⁻¹) ∧
    ∃ (_ : c.rootDatumH.IsReduced) (δ : (K ≃ₐ[F] K) →* RootPairing.Aut c.rootDatumH)
        (g : ComplexGL L.n) (ω : c.rootDatumH.weylGroup),
      DualTits.TwistData D.group c.rootDatumH c.baseH
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q c.dualTorus c.rootHomH sH ∧
        DualTits.TwistData D.group c.rootDatumH baseH
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q dualTorus rootHomH sH ∧
        Cover.CanonicalEmbedding.IsPinningTransport D.group c.rootDatumH c.baseH baseH
          c.dualTorus dualTorus c.rootHomH rootHomH g ω ∧
        ∀ w, sH w = g * sH w * g⁻¹ := by
  obtain ⟨v, hP, hPH, -, -, cc, ⟨hsG, hsH, cG, cH, hχG, hχH, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨v', -, -, -, -, cc', ⟨hsG', hsH', cG', cH', hχG', hχH', -⟩, -⟩ := hc'.deltaIIITwo
  obtain ⟨⟨hred, hlG, -⟩, hredH, hlH, -⟩ :=
    hT F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG c hreg hc
  obtain ⟨⟨-, hlG', -⟩, -, hlH', -⟩ :=
    hT F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG _ hreg hc'
  obtain ⟨⟨Dc, hWc, hjc, hxc⟩, hHc⟩ :=
    hR F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG c hreg hc
  obtain ⟨⟨Dc', hWc', hjc', hxc'⟩, hHc'⟩ :=
    hR F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG _ hreg hc'
  obtain ⟨g₀, hg₀, hg₀t⟩ := exists_conj_dualTorus_of_isQuasiSplitChoice hE hD hc hc'
  obtain ⟨-, hH, -⟩ := hD.dualH
  refine ⟨⟨hred, hP.autHom, ?_⟩, ⟨hredH, hPH.autHom, ?_⟩⟩
  · obtain ⟨g, ω, φ, hgs, htr⟩ := hS F K c.torus _ c.rootDatum c.base base W
      { q with continuous_toFun := hD.continuous } L.toMatrixLGroup Dc Dc' s₀ hWc hWc'
      ⟨⟨g₀, D.le hg₀⟩, 1, fun t => by rw [hjc', hjc]; exact hg₀t t⟩
    refine ⟨g.val, ω, twistData_of_isChiEmbedding hsG hlG hP.autHom_coweightMap hχG,
      twistData_of_isChiEmbedding hsG' hlG' hP.autHom_coweightMap hχG', ?_, fun w => ?_⟩
    · refine ⟨g.property, fun a => htr.mem_base_iff a, fun t => ?_, fun a ha z => ?_⟩
      · have e := htr.torusEmbedding_eq t
        rw [hjc', hjc] at e
        exact e
      · have e := htr.rootEmbedding_eq ha z
        rw [hxc' a ha, hxc _ ((htr.mem_base_iff a).mp ha)] at e
        exact e
    · rw [← hgs w, mul_inv_cancel_right]
  · obtain ⟨DcH, hWcH, hjcH, hxcH⟩ := hHc hH
    obtain ⟨DcH', hWcH', hjcH', hxcH'⟩ := hHc' hH
    obtain ⟨g, ω, φ, hgs, htr⟩ := hS F K c.torus _ c.rootDatumH c.baseH baseH W
      { q with continuous_toFun := hD.continuous } ⟨L.n, D.group, hH⟩ DcH DcH' sH hWcH hWcH'
      ⟨⟨g₀, hg₀⟩, 1, fun t => by rw [hjcH', hjcH]; exact hg₀t t⟩
    refine ⟨g.val, ω, twistData_of_isChiEmbedding hsH hlH hPH.autHom_coweightMap hχH,
      twistData_of_isChiEmbedding hsH' hlH' hPH.autHom_coweightMap hχH', ?_, fun w => ?_⟩
    · refine ⟨g.property, fun a => htr.mem_base_iff a, fun t => ?_, fun a ha z => ?_⟩
      · have e := htr.torusEmbedding_eq t
        rw [hjcH', hjcH] at e
        exact e
      · have e := htr.rootEmbedding_eq ha z
        rw [hxcH' a ha, hxcH _ ((htr.mem_base_iff a).mp ha)] at e
        exact e
    · rw [← hgs w, mul_inv_cancel_right]

end Choice

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- `Weil.SplittingChangeTransportReductionStatement`: the four inputs give
`Weil.SplittingChangeTransportStatement`. -/
theorem splittingChangeTransportReduction :
    SplittingChangeTransportReductionStatement.{u} := by
  intro hT hS hE hR F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH hD γH γG c sT base baseH dualTorus rootHom rootHomH hreg hc hc'
  exact exists_twistData_pinningTransport hT hS hE hR hD hreg hc hc'

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch

namespace Weil

universe u

/-- `Cover.PinnedDualGroup.PinnedConjugationStatement` and `DeltaIIITwoChoicePinnedStatement`
give `RegularChoiceSplittingRealizationStatement`. -/
theorem choiceSplittingRealizationFromPinned :
    ChoiceSplittingRealizationFromPinnedStatement.{u} := by
  intro hC hPin F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH hD γH γG c hreg hc
  obtain ⟨v, hP, hPH, -, -, cc, ⟨hsG, hsH, cG, cH, hχG, hχH, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨⟨-, Gc, hjG, hxG⟩, -, hH, Hc, hjH, hxH⟩ :=
    hPin F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG c hreg hc
  obtain ⟨jG, x₀, G₀, hWG, -⟩ := hD.dualG
  obtain ⟨xH, hH₀, H₀, hWH, -⟩ := hD.dualH
  refine ⟨⟨Gc, ⟨hsG.section_mem, hsG.section_mul, hWG.locallyConstant, fun w => ?_⟩,
    fun t => by rw [hjG], hxG⟩, fun _ => ⟨Hc, ⟨hsH.section_mem, hsH.section_mul,
      hWH.locallyConstant, fun w => ?_⟩, fun t => by rw [hjH], hxH⟩⟩
  · obtain ⟨ω, hω⟩ := exists_weyl_conj_of_isChiEmbedding hχG w
    refine hC F K c.torus _ c.rootDatum c.base W { q with continuous_toFun := hD.continuous }
      L.toMatrixLGroup Gc w (s₀ w) (hsG.section_mem w) ⟨ω, fun t => ?_⟩ fun i hi => ?_
    · rw [hjG]
      exact hω t
    · obtain ⟨i', hi', hx⟩ := hsG.section_root w i hi
      refine ⟨i', hi', fun z => ?_⟩
      rw [hxG i hi, hxG i' hi']
      exact hx z
  · obtain ⟨ω, hω⟩ := exists_weyl_conj_of_isChiEmbedding hχH w
    refine hC F K c.torus _ c.rootDatumH c.baseH W { q with continuous_toFun := hD.continuous }
      ⟨L.n, D.group, hH⟩ Hc w (sH w) (hsH.section_mem w) ⟨ω, fun t => ?_⟩ fun i hi => ?_
    · rw [hjH]
      exact hω t
    · obtain ⟨i', hi', hx⟩ := hsH.section_root w i hi
      refine ⟨i', hi', fun z => ?_⟩
      rw [hxH i hi, hxH i' hi']
      exact hx z

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

namespace RootDatumChoice

/-- A linear equivalence `f` of weight lattices and a bijection `σ` of indices with
`f(α_i) = β_{σ i}` and `⟨f m, β_{σ i}^∨⟩ = ⟨m, α_i^∨⟩` give an equivalence of root pairings with
weight map `f`; its coweight map is the transpose of `f`. -/
theorem exists_equiv_of_weightEquiv {I I' M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [AddCommGroup N'] (P : RootPairing I ℤ M N) (Q : RootPairing I' ℤ M' N')
    (f : M ≃ₗ[ℤ] M') (σ : I ≃ I') (hroot : ∀ i, f (P.root i) = Q.root (σ i))
    (hcoroot : ∀ i m, Q.toLinearMap (f m) (Q.coroot (σ i)) = P.toLinearMap m (P.coroot i)) :
    ∃ e : P.Equiv Q, ∀ m, e.weightMap m = f m := by
  refine ⟨{
    weightMap := f
    coweightMap := Q.flip.toPerfPair.trans (f.dualMap.trans P.flip.toPerfPair.symm)
    indexEquiv := σ
    weight_coweight_transpose := by ext; simp
    root_weightMap := by
      ext i
      exact hroot i
    coroot_coweightMap := by
      ext i'
      obtain ⟨i, rfl⟩ := σ.surjective i'
      rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
      ext m
      simpa using hcoroot i m
    bijective_weightMap := f.bijective
    bijective_coweightMap := LinearEquiv.bijective _ }, fun m => rfl⟩

/-- If `j_G(t) = j_H(t ∘ ℓ)` for injective homomorphisms `j_G`, `j_H` of the character groups
`Hom(Y, ℂ^×)` and `Hom(Y_H, ℂ^×)` to `GL_n(ℂ)`, and every `j_H(s)` lies in the image of `j_G`,
then `ℓ : Y_H → Y` is bijective. -/
theorem bijective_of_dualTorus {Y YH : Type*} [AddCommGroup Y] [AddCommGroup YH] {n : ℕ}
    (ℓ : YH →+ Y) (jG : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (jH : (Multiplicative YH →* ℂˣ) →* ComplexGL n) (hG : Function.Injective jG)
    (hH : Function.Injective jH) (ht : ∀ t, jH (t.comp ℓ.toMultiplicative) = jG t)
    (hr : ∀ s, ∃ t, jG t = jH s) : Function.Bijective ℓ := by
  constructor
  · intro y y' hy
    apply Cover.eq_of_forall_dualPoint_eq
    intro s
    obtain ⟨t, hst⟩ := hr s
    rw [← ht] at hst
    rw [← hH hst]
    change t (Multiplicative.ofAdd (ℓ y)) = t (Multiplicative.ofAdd (ℓ y'))
    rw [hy]
  · intro y
    have h0 : (QuotientAddGroup.mk' ℓ.range y : Y ⧸ ℓ.range) = QuotientAddGroup.mk' ℓ.range 0 := by
      apply Cover.eq_of_forall_dualPoint_eq
      intro u
      let t : Multiplicative Y →* ℂˣ := u.comp (QuotientAddGroup.mk' ℓ.range).toMultiplicative
      have hcomp : t.comp ℓ.toMultiplicative = 1 := by
        refine MonoidHom.ext fun z => ?_
        change u (Multiplicative.ofAdd (QuotientAddGroup.mk' ℓ.range (ℓ (Multiplicative.toAdd z)))) = 1
        have h0 : QuotientAddGroup.mk' ℓ.range (ℓ (Multiplicative.toAdd z)) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨_, rfl⟩)
        rw [h0, ofAdd_zero, map_one]
      have ht1 : t = 1 := by
        apply hG
        rw [← ht, hcomp, map_one, map_one]
      have := DFunLike.congr_fun ht1 (Multiplicative.ofAdd y)
      have h0 := DFunLike.congr_fun ht1 (Multiplicative.ofAdd 0)
      exact this.trans h0.symm
    rw [map_zero] at h0
    obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff y).1 h0
    exact ⟨x, hx⟩

end RootDatumChoice

open RootDatumChoice

/-- Langlands–Shelstad §1.3, data of `TransferFactor.Weil.IsQuasiSplitTransferData`: the admissible embedding
of the choices identifies the root data of the pinnings with those of the choices. -/
theorem deltaIIITwoChoiceRootDatum : DeltaIIITwoChoiceRootDatumStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH hData
    γH γG c hreg hc
  obtain ⟨pH, eH, hconjH, hτ⟩ := hc.dualTorus_eq
  obtain ⟨pG, e, pH', eH', hconjG, hconjH', hadm⟩ := hc.admissible
  have hsqG := ConjugatingIsoRoots.square dG c.inclusion pG e hconjG
  have hsqH := ConjugatingIsoRoots.square dH c.inclusionH pH eH hconjH
  have hsqH' := ConjugatingIsoRoots.square dH c.inclusionH pH' eH' hconjH'
  set bf := (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding with hbf
  -- the automorphism `e_H'⁻¹ ∘ e_H` of the pinned torus of `H` is in its Weyl group
  have hσ : IsNormalizingPoint dH.toSplitPinning.inclusion
      (((basePoints F K H).symm pH')⁻¹ * (basePoints F K H).symm pH) (eH ≪≫ eH'.symm) := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq eH' _ dH.toSplitPinning.inclusion _ hsqH'.symm
    rw [IsNormalizingPoint, innerIso_mul_hom, ← Category.assoc, hsqH]
    change _ = CommGroupScheme.groupHom eH.hom ≫ CommGroupScheme.groupHom eH'.inv ≫
      dH.toSplitPinning.inclusion
    rw [h1, Category.assoc]
  -- the homomorphism `T̄_H → T̄` of pinned tori inducing `ℓ`
  let Lm : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus := eH'.hom ≫ bf ≫ e.inv
  have hL : ∀ y, y ≫ Lm = ℓ y := by
    intro y
    calc y ≫ Lm = (y ≫ eH'.hom ≫ bf) ≫ e.inv := by simp only [Lm, Category.assoc]
      _ = ℓ y := by rw [hadm y, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcorr : ∀ j, ∃ a, dH.toSplitPinning.rootDatum.coroot j ≫ Lm =
      dG.toSplitPinning.rootDatum.coroot a ∧ ∀ y,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root a) (y ≫ Lm) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y := by
    intro j
    obtain ⟨a, ha, hpa⟩ := endoscopicRootCorrespondence F K W L aL D q G H a₀ dsc dG dH ℓ pair
      art jH s₀ sH hData j
    exact ⟨a, by rw [hL, ha], fun y => by rw [hL, hpa]⟩
  obtain ⟨n, θ, hn, hθ⟩ := exists_normalizingPoint_comp_eq_of_coroots dH.isConnectedReductive
    dH.toSplitPinning.inclusion dH.toSplitPinning.isMaximalTorus dH.toSplitPinning.isSplitTorus
    dG.toSplitPinning.isSplitTorus dG.toSplitPinning.inclusion dH.toSplitPinning.rootDatum
    dH.toSplitPinning.isRootDatum dG.toSplitPinning.rootDatum dG.toSplitPinning.isRootDatum Lm
    hcorr hσ
  -- the conjugating isomorphism `E = e ∘ θ` with `f ∘ e_H = E ∘ L`
  let E := θ ≪≫ e
  have hmor : eH.hom ≫ bf = Lm ≫ E.hom := by
    have h2 : eH'.hom ≫ bf = Lm ≫ e.hom := by
      simp only [Lm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc eH.hom ≫ bf = (eH ≪≫ eH'.symm).hom ≫ eH'.hom ≫ bf := by simp
      _ = Lm ≫ θ.hom ≫ e.hom := by rw [h2, ← Category.assoc, hθ, Category.assoc]
  have hτE : ∀ y, cocharacterTransport dH eH c.embedding y = ℓ y ≫ E.hom := by
    intro y
    change y ≫ eH.hom ≫ bf = _
    rw [hmor, ← Category.assoc, hL]
  have hn' : dG.toSplitPinning.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso n).hom =
      CommGroupScheme.groupHom θ.hom ≫ dG.toSplitPinning.inclusion := hn
  have hsqE : dG.toSplitPinning.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        ((basePoints F K G).symm pG * n)).hom =
      CommGroupScheme.groupHom E.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion := by
    rw [innerIso_mul_hom, ← Category.assoc, hn', Category.assoc, hsqG]
    rfl
  have hR := IsRootDatumOf.torusTransport E _ hsqE dG.toSplitPinning.isRootDatum
  have hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp :=
    IsSplitTorus.of_iso (ConjugatingIsoRoots.groupIso e.symm) dG.toSplitPinning.isSplitTorus
  have hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) := by
    have h1 := (dG.toSplitPinning.isMaximalTorus.comp_iso
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        ((basePoints F K G).symm pG))).iso_comp (ConjugatingIsoRoots.groupIso e.symm)
    rw [hsqG] at h1
    change IsMaximalTorus (CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) at h1
    rw [Iso.inv_hom_id] at h1
    exact (Category.id_comp ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)) ▸ h1
  obtain ⟨g, hg1, hg2⟩ := rootDatumUniqueness K _ dG.isConnectedReductive
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus) hsplit _ hmax
    dG.rootIndex _ (torusTransportRootDatum E dG.toSplitPinning.rootDatum) c.rootDatum hR
    hc.rootDatum
  have hgr : ∀ a, c.rootDatum.root (g a) = E.inv ≫ dG.toSplitPinning.rootDatum.root a :=
    fun a => congrFun hg1 a
  have hgc : ∀ a, c.rootDatum.coroot (g a) = dG.toSplitPinning.rootDatum.coroot a ≫ E.hom :=
    fun a => congrFun hg2 a
  have hpairG : ∀ a m, c.rootDatum.toLinearMap (c.rootDatum.root (g a)) (m ≫ E.hom) =
      dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root a) m := by
    intro a m
    rw [hgr, hc.rootDatum.1, dG.toSplitPinning.isRootDatum.1]
    exact latticePairing_congr E _ m
  -- the `G` side
  obtain ⟨eG, heG⟩ := exists_equiv_of_weightEquiv dG.toSplitPinning.rootDatum.flip
    c.rootDatum.flip (cocharacterLattice.congr E).toIntLinearEquiv g
    (fun a => (hgc a).symm) (fun a m => hpairG a m)
  refine ⟨⟨eG, fun t => ?_⟩, ?_⟩
  · have hw : cocharacterTransport dH eH c.embedding = eG.weightMap.toAddMonoidHom.comp ℓ := by
      refine AddMonoidHom.ext fun y => ?_
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, heG, hτE]
      rfl
    rw [hτ t, hw]
  -- the `H` side: `ℓ` is bijective
  obtain ⟨jG, x₀, Ĝ, -, -, -, hGs, hcompat⟩ := hData.dualG
  obtain ⟨xH, hconn, Ĥ, -, -, -, hHs⟩ := hData.dualH
  have hℓ : Function.Bijective ℓ := by
    refine bijective_of_dualTorus ℓ jG jH hGs.1.injective hHs.1.injective hcompat.torus
      (fun s => ?_)
    obtain ⟨t, ht⟩ := hGs.1.centralizer_le _ (D.le (hHs.1.torus_mem s)) (fun t => by
      rw [← hcompat.torus, ← map_mul, ← map_mul]
      exact congrArg jH (mul_comm s _))
    exact ⟨t, ht⟩
  have hτbij : Function.Bijective (cocharacterTransport dH eH c.embedding) := by
    have : ⇑(cocharacterTransport dH eH c.embedding) = (cocharacterLattice.congr E) ∘ ℓ :=
      funext hτE
    rw [this]
    exact (cocharacterLattice.congr E).bijective.comp hℓ
  -- the roots of `H` among those of `G`
  choose a ha hpa using hcorr
  have hLroot : ∀ j, Lm ≫ dG.toSplitPinning.rootDatum.root (a j) =
      dH.toSplitPinning.rootDatum.root j := by
    intro j
    apply (LinearMap.IsPerfPair.bijective_left dH.toSplitPinning.rootDatum.toLinearMap).injective
    ext y
    rw [← hpa j y, dH.toSplitPinning.isRootDatum.1, dG.toSplitPinning.isRootDatum.1]
    exact (latticePairing_comp_hom Lm _ y).symm
  have hRH := IsRootDatumOf.torusTransport eH _ hsqH dH.toSplitPinning.isRootDatum
  have hbfroot : ∀ j, bf ≫ c.rootDatum.root (g (a j)) =
      eH.inv ≫ dH.toSplitPinning.rootDatum.root j := by
    intro j
    have h3 : bf = eH.inv ≫ Lm ≫ E.hom := by rw [← hmor, Iso.inv_hom_id_assoc]
    rw [hgr, h3, ← hLroot j]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hfin := roots_baseChange_finite hData.reductive c.inclusion hsplit
  have hmemH : ∀ j, c.rootDatum.root (g (a j)) ∈
      Set.range c.rootDatumH.root := by
    intro j
    rw [hc.rootsH]
    classical
    simp only [rootFinsetFrom, Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨(mem_rootFinset hfin).2 ?_, ?_⟩
    · change _ ∈ roots _
      rw [← hc.rootDatum.2.1]
      exact ⟨_, rfl⟩
    · change bf ≫ c.rootDatum.root (g (a j)) ∈ roots _
      rw [hbfroot, ← hRH.2.1]
      exact ⟨j, rfl⟩
  choose k hk using hmemH
  have hkc : ∀ j, c.rootDatumH.coroot (k j) = c.rootDatum.coroot (g (a j)) := by
    intro j
    obtain ⟨i', hr', hc'⟩ := hc.rootSubpairing.root (k j)
    rw [hc', c.rootDatum.root.injective (hr'.symm.trans (hk j))]
  -- Precomposition `χ ↦ bf ≫ χ` is injective on characters of `T_K`.
  have hbfinj : ∀ χ χ' : splitCharacters F K c.torus, bf ≫ χ = bf ≫ χ' → χ = χ' := by
    intro χ χ' hχ
    apply (LinearMap.IsPerfPair.bijective_left c.rootDatum.toLinearMap).injective
    ext y'
    obtain ⟨y, rfl⟩ := hτbij.2 y'
    rw [hc.rootDatum.1]
    change latticePairing _ χ (y ≫ eH.hom ≫ bf) = latticePairing _ χ' (y ≫ eH.hom ≫ bf)
    rw [latticePairing_comp_hom (eH.hom ≫ bf), latticePairing_comp_hom (eH.hom ≫ bf),
      Category.assoc, Category.assoc, hχ]
  have hkbij : Function.Bijective k := by
    constructor
    · intro j j' hj
      have h1 : c.rootDatum.root (g (a j)) = c.rootDatum.root (g (a j')) := by
        rw [← hk, ← hk, hj]
      have h2 := g.injective (c.rootDatum.root.injective h1)
      apply dH.toSplitPinning.rootDatum.root.injective
      rw [← hLroot, ← hLroot, h2]
    · intro x
      have hx : c.rootDatumH.root x ∈
          (↑(rootFinsetFrom K c.inclusion c.inclusionH c.embedding) :
            Set (splitCharacters F K c.torus)) := by
        rw [← hc.rootsH]
        exact ⟨x, rfl⟩
      classical
      simp only [rootFinsetFrom, Finset.coe_filter, Set.mem_ofPred_eq] at hx
      have hx2 : bf ≫ c.rootDatumH.root x ∈ roots _ := hx.2
      rw [← hRH.2.1] at hx2
      obtain ⟨j, hj⟩ := hx2
      refine ⟨j, c.rootDatumH.root.injective (hbfinj _ _ ?_)⟩
      rw [hk, hbfroot]
      exact hj
  obtain ⟨eH'', heH''⟩ := exists_equiv_of_weightEquiv dH.toSplitPinning.rootDatum.flip
    c.rootDatumH.flip
    (LinearEquiv.ofBijective (cocharacterTransport dH eH c.embedding).toIntLinearMap hτbij)
    (Equiv.ofBijective k hkbij)
    (fun j => by
      change cocharacterTransport dH eH c.embedding (dH.toSplitPinning.rootDatum.coroot j) =
        c.rootDatumH.coroot (k j)
      rw [hkc, hgc, hτE, ← hL, ha])
    (fun j m => by
      change c.rootDatumH.toLinearMap (c.rootDatumH.root (k j))
          (cocharacterTransport dH eH c.embedding m) =
        dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) m
      rw [hc.rootSubpairing.pairing, hk, hτE, ← hL, hpairG, hpa])
  have hw : cocharacterTransport dH eH c.embedding = eH''.weightMap.toAddMonoidHom := by
    refine AddMonoidHom.ext fun y => ?_
    rw [LinearMap.toAddMonoidHom_coe, heH'']
    rfl
  exact ⟨eH'', fun t => by rw [hτ t, hw]⟩

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
