import Langlands.Endoscopy.TransferFactor.ArchDualityProof
import Langlands.Endoscopy.TransferFactor.ArchFirstComparisons

/-! # Comparison under transport of the two tori -/

noncomputable section

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

section Values

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]

/-- The Tate–Nakayama values of a fixed `κ` are those of a homomorphism `H¹(F, T) → ℂ^×`
(local duality for tori). -/
theorem exists_hom_hasSignValue_iff (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T)) :
    ∃ χ : TorusH1 F K T →* ℂˣ, ∀ y v, HasSignValue F K T κ y v ↔ χ y = v := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := signDuality F K T hT
  exact ⟨e (component _ κ), fun y v => (he κ y v).symm⟩

end Values

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G)
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G}
  (hi : IsMaximalTorus i) (hi' : IsMaximalTorus i')

/-- Transport of `Δ_I Δ_III₁` (Langlands–Shelstad Lemmas 3.2.B and 3.4.A), for a quasi-split
choice: values `v₁` of `Δ_I` and `v₃` of `Δ_III₁` for the torus `T`, its `a`-data and `s_T`
give values `v₁'` and `v₃'` for `T'`, the transported `a`-data and `s_T ∘ φ⁻¹`, with
`v₁' v₃' = v₁ v₃`. Here `φ` and `φ_sc` are on `K`-points the conjugation by `h' h⁻¹`. -/
theorem deltaIDeltaIIIOne_transport [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K] [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints T.toGrp (CommAlgCat.of F F)) (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (hreg : CentralizerLeTorus F K (choiceWithTorus a₀ i hi) γT)
    (hreg' : CentralizerLeTorus F K (choiceWithTorus a₀ i' hi') γT')
    (h h' : affinePoints a₀.cover (CommAlgCat.of F K)) (φ : T ≅ T')
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (hconj : coverPoints F K a₀ h * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT))
    (hconj' : coverPoints F K a₀ h' * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h')⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i' hi') (GaloisPoint.extend F K T'.toGrp γT'))
    (htorus : ∀ t, torusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      coverPoints F K a₀ (h' * h⁻¹) * torusPoints F K (choiceWithTorus a₀ i hi) t *
        (coverPoints F K a₀ (h' * h⁻¹))⁻¹)
    (hsc : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      (h' * h⁻¹) * scTorusPoints F K (choiceWithTorus a₀ i hi) t * (h' * h⁻¹)⁻¹)
    (hinv' : ∃ y, IsInvariantClass F K (choiceWithTorus a₀ i' hi') γG γT' y)
    (aData : splitCharacters F K T → Kˣ)
    (sT : Multiplicative ((choiceWithTorus a₀ i hi).lattice K) →* ℂˣ) (v₁ v₃ : ℂˣ)
    (hv₁ : IsDeltaIValue F K (choiceWithTorus a₀ i hi) dsc aData sT v₁)
    (hv₃ : IsDeltaIIIOneValue F K (choiceWithTorus a₀ i hi) γG γT sT v₃) :
    ∃ v₁' v₃' : ℂˣ,
      IsDeltaIValue F K (choiceWithTorus a₀ i' hi') dsc
          (fun α => aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α))
          (sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₁' ∧
        IsDeltaIIIOneValue F K (choiceWithTorus a₀ i' hi') γG γT'
          (sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₃' ∧
        v₁' * v₃' = v₁ * v₃ := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨hd, ha, aSc, c₁, κ, haSc, ⟨z, hz, hzs, rfl⟩, hκ, hv₁⟩ := hv₁
  obtain ⟨c₃, κ₃, ⟨z₃, hz₃, ⟨h₃, hconj₃, hz₃h⟩, rfl⟩, hκ₃, hv₃⟩ := hv₃
  obtain ⟨_, z₂, hz₂, ⟨h₂, hconj₂, hz₂h⟩, rfl⟩ := hinv'
  obtain rfl : κ = κ₃ := Subtype.ext (hκ.trans hκ₃.symm)
  have hx := scTorus_transport_conj a₀ hi hi' γG γT γT' hreg hreg' hconj hconj' hconj₃ hconj₂
    φsc hsc
  have hz₂h' : ∀ σ : K ≃ₐ[F] K, scTorusPoints F K (choiceWithTorus a₀ i' hi') (z₂.val σ) =
      ((h₂ * h₃⁻¹) * h₃) * (σ • ((h₂ * h₃⁻¹) * h₃))⁻¹ := by
    intro σ
    rw [inv_mul_cancel_right]
    exact hz₂h σ
  have hsplit := isSplittingInvariant_transport a₀ hi hi' dsc φsc (h₂ * h₃⁻¹) hx aSc z hz hzs
    z₃ hz₃ h₃ hz₃h z₂ hz₂ hz₂h'
  obtain ⟨κ', hκ', hp⟩ := exists_fixedDual_transport a₀ hi hi' φ φsc (h' * h⁻¹) htorus hsc sT κ hκ
  obtain ⟨χ, hχ⟩ := exists_hom_hasSignValue_iff _ (choiceWithTorus a₀ i' hi').scPreimage_isTorus κ'
  have hA := (hχ _ _).mp (hasSignValue_torusH1Map F K _ _ φsc.hom hp hv₁)
  have hB := (hχ _ _).mp (hasSignValue_torusH1Map F K _ _ φsc.hom hp hv₃)
  have hR := mem_rootFinset_transport_iff i i' hi.1 φ (coverPoints F K a₀ (h' * h⁻¹)) htorus
  refine ⟨χ (torusH1Map F K φsc.hom (lcClass z hz) * (torusH1Map F K φsc.hom (lcClass z₃ hz₃))⁻¹ *
      lcClass z₂ hz₂), (χ (lcClass z₂ hz₂))⁻¹,
    ⟨hd, isADatum_transport φ hR ha, _, _, κ', fun α hα => ?_, hsplit, hκ', (hχ _ _).mpr rfl⟩,
    ⟨lcClass z₂ hz₂, κ', ⟨z₂, hz₂, ⟨h₂, hconj₂, hz₂h⟩, rfl⟩, hκ', (hχ _ _).mpr (inv_inv _).symm⟩,
    ?_⟩
  · beta_reduce
    rw [← haSc _ ((hR α).mp hα)]
    change aSc ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φsc.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i' hi').scToTorus ≫ α) =
      aSc ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i hi).scToTorus ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α)
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      baseChange_scToTorus_transport a₀ hi hi' φ φsc _ htorus hsc]
  · rw [map_mul, map_mul, map_inv, hA, hB, inv_inv, mul_inv_cancel_right]

end Transport

namespace Weil

/-- Transport of `Δ_I Δ_III₁` along isomorphisms satisfying `IsChoiceTransport`
(Langlands–Shelstad Lemmas 3.2.B and 3.4.A): `Weil.DeltaIDeltaIIIOneTransportStatement` holds. -/
theorem deltaIDeltaIIIOneTransport : Weil.DeltaIDeltaIIIOneTransportStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH _
    γH γG c c' _ _ hc' hT hT' _ _ h h' φ φsc ψ hφ v₁ v₃ hv₁ hv₃
  obtain ⟨_, y, _, hy, _⟩ := hc'.deltaIIIOne
  exact deltaIDeltaIIIOne_transport a₀ c.isMaximal c'.isMaximal dsc γG c.image c'.image hT hT'
    h h' φ φsc hφ.conj hφ.conj' hφ.torus hφ.scTorus ⟨y, hy⟩ c.aData c.sT v₁ v₃ hv₁ hv₃

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

namespace Weil

/-- The reduction of the step `Weil.DeltaZeroAlongTransportStatement`: all remaining choices of `c`
are carried to the embedding data of `c'` along `φ`. -/
theorem deltaZeroAlongTransportReduction :
    Weil.DeltaZeroAlongTransportReductionStatement.{u} := by
  intro hDI hcls F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    v hd γH γG c c' hreg hc hc' hcent hcent' hcH hcH' h h' φ φsc ψ ht
  have hT : IsTorus c.torus.toGrp := c.isMaximal.1
  have hT' : IsTorus c'.torus.toGrp := c'.isMaximal.1
  have hX := splitCharactersCongr_galois (K := K) φ
  have hY := splitCocharactersCongr_galois (K := K) φ
  obtain ⟨eR⟩ : Nonempty (rootFinset K c.inclusion ≃ rootFinset K c'.inclusion) :=
    ⟨(splitCharactersCongr K φ).toEquiv.subtypeEquiv fun α => (ht.mem_rootFinset α).symm⟩
  obtain ⟨eRH⟩ : Nonempty (rootFinsetFrom K c.inclusion c.inclusionH c.embedding ≃
      rootFinsetFrom K c'.inclusion c'.inclusionH c'.embedding) :=
    ⟨(splitCharactersCongr K φ).toEquiv.subtypeEquiv fun α => (ht.mem_rootFinsetFrom α).symm⟩
  obtain ⟨hcoc, -⟩ := hcls F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hd γH γG c hreg hc
  have hV : ∀ w : ℂˣ,
      IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH w →
      IsDeltaIIITwoValue D
        (pairingTransport c.rootDatum eR (splitCharactersCongr K φ) (splitCocharactersCongr K φ))
        (baseTransport c.rootDatum eR (splitCharactersCongr K φ) (splitCocharactersCongr K φ)
          c.base)
        (pairingTransport c.rootDatumH eRH (splitCharactersCongr K φ)
          (splitCocharactersCongr K φ))
        (baseTransport c.rootDatumH eRH (splitCharactersCongr K φ) (splitCocharactersCongr K φ)
          c.baseH)
        (characterLattice.galoisRepresentation F K c'.torus)
        (cocharacterLattice.galoisRepresentation F K c'.torus) q (pair c'.torus)
        (Abelianization.of c'.image) (fun α => c.weilChi ((splitCharactersCongr K φ).symm α))
        (dualEmbeddingTransport (splitCocharactersCongr K φ) c.dualTorus)
        (fun i => c.rootHom (eR.symm i)) (fun i => c.rootHomH (eRH.symm i)) s₀ sH w :=
    fun w hw => hw.transport D c.rootDatum eR c.base c.rootDatumH eRH c.baseH
      (splitCharactersCongr K φ) (splitCocharactersCongr K φ) q hX hY
      (fun i => by simp) (fun i => by simp) (hd.correspondence.pairing c'.torus hT') hcoc
      (fun a ha => ht.pair_eq hd.correspondence hT hT' a ha)
  obtain ⟨v₁, hv₁⟩ := hc.deltaI
  obtain ⟨v₃, hv₃⟩ := hc.deltaIIIOne
  obtain ⟨w₂, hw₂⟩ := hc.deltaIIITwo
  obtain ⟨v₁', v₃', hv₁', hv₃', -⟩ := hDI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hd
    γH γG c c' hreg hc hc' hcent hcent' hcH hcH' h h' φ φsc ψ ht v₁ v₃ hv₁ hv₃
  refine ⟨fun α => c.aData ((splitCharactersCongr K φ).symm α),
    fun α => c.chi ((splitCharactersCongr K φ).symm α),
    fun α => c.weilChi ((splitCharactersCongr K φ).symm α),
    c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative,
    pairingTransport c.rootDatum eR (splitCharactersCongr K φ) (splitCocharactersCongr K φ),
    baseTransport c.rootDatum eR (splitCharactersCongr K φ) (splitCocharactersCongr K φ) c.base,
    pairingTransport c.rootDatumH eRH (splitCharactersCongr K φ) (splitCocharactersCongr K φ),
    baseTransport c.rootDatumH eRH (splitCharactersCongr K φ) (splitCocharactersCongr K φ)
      c.baseH,
    dualEmbeddingTransport (splitCocharactersCongr K φ) c.dualTorus,
    fun i => c.rootHom (eR.symm i), fun i => c.rootHomH (eRH.symm i),
    ⟨hc'.rational, hc'.admissible, hc'.point, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨v₁', hv₁'⟩,
      ⟨v₃', hv₃'⟩, ⟨w₂, hV w₂ hw₂⟩⟩,
    ht.deltaIIOf_eq hc.aDatum hc.chiDatum, ht.deltaIVOf_eq v,
    fun v₁ v₃ h1 h3 => hDI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hd
      γH γG c c' hreg hc hc' hcent hcent' hcH hcH' h h' φ φsc ψ ht v₁ v₃ h1 h3,
    hV⟩
  · exact hc.aDatum.congr (splitCharactersCongr K φ) hX ht.mem_rootFinset (fun α => by simp)
  · exact hc.chiDatum.congr (splitCharactersCongr K φ) hX ht.mem_rootFinset (fun α => by simp)
  · intro α hα w hw
    obtain ⟨β, rfl⟩ := (splitCharactersCongr K φ).surjective α
    change c.weilChi ((splitCharactersCongr K φ).symm (splitCharactersCongr K φ β)) w =
      c.chi ((splitCharactersCongr K φ).symm (splitCharactersCongr K φ β))
        (art (plusStabilizer q (characterLattice.galoisRepresentation F K c'.torus)
          (splitCharactersCongr K φ β)) w)
    rw [AddEquiv.symm_apply_apply, plusStabilizer_transport q (splitCharactersCongr K φ) hX β]
    rw [plusStabilizer_transport q (splitCharactersCongr K φ) hX β] at hw
    exact hc.chi_weilChi β ((ht.mem_rootFinset β).1 hα) w hw
  · exact IsRootDatumOf.pairingTransport ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)
      eR _ ht.baseChange_inclusion hc.rootDatum
  · exact IsRootSubpairing.transport c.rootDatum eR _ _ c.rootDatumH eRH hc.rootSubpairing
  · ext α'
    obtain ⟨α, rfl⟩ := (splitCharactersCongr K φ).surjective α'
    change splitCharactersCongr K φ α ∈ Set.range (pairingTransport c.rootDatumH eRH
        (splitCharactersCongr K φ) (splitCocharactersCongr K φ)).root ↔
      splitCharactersCongr K φ α ∈ (rootFinsetFrom K c'.inclusion c'.inclusionH c'.embedding : Set _)
    rw [range_pairingTransport_root, hc.rootsH, (splitCharactersCongr K φ).injective.mem_set_image,
      Finset.mem_coe, Finset.mem_coe, ht.mem_rootFinsetFrom]
  · obtain ⟨hH, eH, hconj, heq⟩ := hc.dualTorus_eq
    refine ⟨hH, eH ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ,
      ht.isConjugatingIso hconj, fun t => ?_⟩
    change c.dualTorus ((dualCongr (splitCocharactersCongr K φ)).symm t) = _
    rw [heq, ht.dualTorus_comp]
  · change dualEmbeddingTransport (splitCocharactersCongr K φ) c.dualTorus
      (c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative) = D.s
    rw [← dualCongr_splitCocharactersCongr, dualEmbeddingTransport_dualCongr]
    exact hc.sT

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

section Transported

variable {F K : Type u} [Field F] [Field K] [Algebra F K] 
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
  {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
  {c : QuasiSplitChoice F K L G H}

/-- For admissible choices, a character `χ` of `T_K` whose pullback to `T_{H,K}` is trivial is
trivial: the embedding of `T̂` in `Ĝ` is injective and factors through the transport of
cocharacters. -/
theorem eq_zero_of_embedding_comp_eq_zero
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))
    (hχ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ χ = 0) :
    χ = 0 := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hs, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨-, e, -, hj⟩ := hc.dualTorus_eq
  refine eq_zero_of_pairing_comp_eq_zero c.rootDatum (cocharacterTransport dH e c.embedding)
    c.dualTorus hs.injective jH hj (fun y => ?_)
  rw [hc.rootDatum.1]
  change latticePairing _ χ (y ≫ e.hom ≫
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding) = 0
  rw [← Category.assoc, latticePairing_comp_hom, hχ, map_zero, LinearMap.zero_apply]

open Multiplicative in
/-- For the data of `TransferFactor.Weil.IsQuasiSplitTransferData` and an admissible choice, the transport of
cocharacters `X_*(T_{dH}) → X_*(T_K)` along a conjugating isomorphism is injective and carries
every coroot of the pinning of `H` to a coroot of `T` coming from `H` (the Weil-type form of
`transported_coroots`). -/
theorem transported_coroots
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    ∃ (h : affinePoints H (CommAlgCat.of F K))
      (e : dH.toSplitPinning.torus ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH),
      IsConjugatingIso dH c.inclusionH h e ∧
      Function.Injective (cocharacterTransport dH e c.embedding) ∧
      ∃ f : dH.rootIndex ↪ ↥(rootFinsetFrom K c.inclusion c.inclusionH c.embedding),
        ∀ i, c.rootDatumH.coroot (f i) =
          cocharacterTransport dH e c.embedding (dH.toSplitPinning.rootDatum.coroot i) := by
  obtain ⟨h, e, he, hj⟩ := hc.dualTorus_eq
  obtain ⟨xH, -, -, -, -, -, hsp⟩ := hd.dualH
  have hp := hsp.1
  obtain ⟨-, -, -, -, -, -, ⟨-, hs, -⟩, -⟩ := hc.deltaIIITwo
  let A := cocharacterTransport dH e c.embedding
  have sur : ∀ t : PinnedDualTorus dH, ∃ s : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ,
      s.comp A.toMultiplicative = t := by
    intro t
    have ht := hs.centralizer_le (jH t) (hp.torus_mem t) (by
      intro s
      rw [hj s, ← map_mul, ← map_mul]
      exact congrArg jH (mul_comm t _))
    obtain ⟨s, hst⟩ := ht
    exact ⟨s, hp.injective ((hj s).symm.trans hst)⟩
  have inj : Function.Injective A := by
    intro a b hEq
    apply characters_separate_lattice dH.toSplitPinning.rootDatum
    intro t
    obtain ⟨s, rfl⟩ := sur t
    change s (ofAdd (A a)) = s (ofAdd (A b))
    rw [hEq]
  have lift : ∀ i, ∃ j, c.rootDatumH.coroot j = A (dH.toSplitPinning.rootDatum.coroot i) := by
    intro i
    let y := dH.toSplitPinning.rootDatum.coroot i
    have hy : y ≠ 0 := dH.toSplitPinning.rootDatum.flip.ne_zero i
    have hv : A y ≠ 0 := fun h0 => hy (inj (h0.trans (map_zero A).symm))
    obtain ⟨u, hu, hm, huact⟩ := (hp.roots_eq y hy).mpr ⟨i, rfl⟩
    apply (hs.roots_eq (A y) hv).mp
    refine ⟨u, hu, hm, ?_⟩
    intro t r
    rw [hj t]
    exact huact (t.comp A.toMultiplicative) r
  choose f hf using lift
  refine ⟨h, e, he, inj, ⟨f, ?_⟩, hf⟩
  intro i j hEq
  apply dH.toSplitPinning.rootDatum.coroot.injective
  apply inj
  rw [← hf i, ← hf j, hEq]

end Transported

local instance baseChangeIsAffineHom {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- Proof of `Weil.EndoscopicCentralizerLeTorusStatement`: the centralizer of `γ_H` in `H(K)`
lies in `T_H(K)`. -/
theorem endoscopicCentralizerLeTorus : Weil.EndoscopicCentralizerLeTorusStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH hd γH γG c hreg hc g hg
  have hA := regularCentralizerNormalizer.{u}
  have hM := conjugatingIsoMaximalTorus.{u}
  have hR := conjugatingIsoRoots.{u}
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hG := hd.reductive
  have hHr := hd.reductiveH
  have : Smooth H.X.hom := hHr.smooth
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨hH, eH, he, hinjA, f, hf⟩ := transported_coroots hd hc
  have hiH : IsMaximalTorus c.inclusionH := hM F K H hHr dH c.torusH c.inclusionH hH eH he
  have hiHK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) :=
    (maximalTorusBaseChange F K H c.torusH c.inclusionH hiH.1 hiH.2.1).1 hiH
  have hiGK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom.left := hiGK.2.1
  have hHK := hHr.baseChange_fieldPoint (algebraBaseMap F K)
  have hTHK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torusH hiH.1
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torus c.isMaximal.1
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence K _ hHK _ hTHK _ hiHK
  obtain ⟨fH, hfH⟩ := hR F K H hHr dH c.torusH c.inclusionH hiH hH eH he J P hP
  -- the points `δ_H` and `γ_T` over `K`
  have hδ : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) := by
    apply (basePoints F K c.torus.toGrp).injective
    change basePoints F K c.torus.toGrp
      ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          (CommGroupScheme.groupHom c.embedding)).hom.hom) = _
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      affinePointsTarget_galoisExtend]
    rfl
  -- the centralizer of `γ_T` in `G(K)` lies in `T(K)`
  have hcentG : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) =
        ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h0 := Weil.choiceCentralizerLeTorus F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
      hd γH γG c hreg hc
    have h1 := (commute_iff_basePoints c.inclusion (GaloisPoint.extend F K _ c.image)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    have h2 := (mem_range_iff_basePoints c.inclusion (basePoints F K G x)).mp (h0 _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  -- `g` commutes with `δ_H` over `K`
  have hgK := (commute_iff_basePoints c.inclusionH (GaloisPoint.extend F K _ c.point) g).mp
    (by rw [affinePointsTarget_galoisExtend, hc.point]; exact hg)
  -- the roots of `T` coming from `H` pull back to roots of `T_H`
  have hQroots : ∀ k, (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫
      c.rootDatumH.root k ∈
        roots ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) := by
    intro k
    have hk : c.rootDatumH.root k ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
      rw [← Finset.mem_coe, ← hc.rootsH]
      exact ⟨k, rfl⟩
    classical
    unfold rootFinsetFrom at hk
    exact (Finset.mem_filter.mp hk).2
  -- the coroots of `T` coming from `H` are the transported coroots of `P`
  have hcor : ∀ x, c.rootDatumH.coroot (f x) = P.coroot (fH x) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding := by
    intro x
    rw [hf x, ← (hfH x).2, Category.assoc]
    rfl
  -- composition with the embedding is injective on cocharacters
  have hinj : ∀ ν ν' : cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH),
      ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        ν' ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding → ν = ν' := by
    intro ν ν' h
    have h1 : cocharacterTransport dH eH c.embedding (ν ≫ eH.inv) =
        cocharacterTransport dH eH c.embedding (ν' ≫ eH.inv) := by
      change (ν ≫ eH.inv) ≫ eH.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        (ν' ≫ eH.inv) ≫ eH.hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact h
    exact (cancel_mono eH.inv).mp (hinjA h1)
  refine (mem_range_iff_basePoints c.inclusionH g).mpr ?_
  exact mem_range_of_commute_of_regular hA hHK _ hiHK hTHK _
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding) c.rootDatum
    hc.rootDatum.1 hc.rootDatum.2.2 c.rootDatumH hc.rootSubpairing.pairing
    hc.rootSubpairing.root hQroots P hP f fH hcor (eq_zero_of_embedding_comp_eq_zero hc) hinj
    (fun s s' h => EquivariantCharacterValueDescent.eq_of_characterValue_eq hTK h)
    _ hcentG _ hδ _ hgK

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

open Cover Generic

universe u v w

namespace RootCorrespondence

/-- Transport automorphisms to the cocharacter lattice using the weight equivalence. -/
private def transport {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃ₗ[ℤ] N) :
    (M ≃ₗ[ℤ] M) →* (N ≃ₗ[ℤ] N) where
  toFun g := e.symm.trans (g.trans e)
  map_one' := LinearEquiv.ext e.apply_symm_apply
  map_mul' g h := by
    ext x
    change e (g (h (e.symm x))) = e (g (e.symm (e (h (e.symm x)))))
    rw [LinearEquiv.symm_apply_apply]

section Pinned

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W} (D : PinnedDualGroup P b L)

local instance monoInclusion : Mono D.pinning.inclusion.hom.hom.left :=
  D.pinning.isMaximalTorus.2.1.mono

private theorem transport_reflection (i : I) :
    transport D.datum.weightEquiv
      (D.pinning.rootDatum.reflection (D.datum.indexEquiv.symm i)) = P.coreflection i := by
  apply LinearEquiv.ext
  intro y
  change D.datum.weightEquiv (D.pinning.rootDatum.reflection (D.datum.indexEquiv.symm i)
    (D.datum.weightEquiv.symm y)) = _
  rw [D.datum.weightEquiv_reflection, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Conjugation on the embedded dual torus is pullback along the inverse Weyl action
on its characters, transported by the root datum of the pinning. -/
private theorem conj_torus (n : normalizerPoints D.pinning.inclusion) (t : SplitDual F K T) :
    D.matrix n * D.torusEmbedding t * (D.matrix n)⁻¹ =
      D.torusEmbedding (t.comp (transport D.datum.weightEquiv
        (weylAction D.pinning.inclusion n)⁻¹).toLinearMap.toAddMonoidHom.toMultiplicative) := by
  let σ := normalizingAut D.pinning.inclusion n
  have hσ : IsNormalizingPoint D.pinning.inclusion n σ :=
    isNormalizingPoint_normalizingAut D.pinning.inclusion n
  have hconj : (n : rationalPoints D.group) *
      rationalPoints.map D.pinning.inclusion (D.torusPoint t) * (n : rationalPoints D.group)⁻¹ =
      rationalPoints.map D.pinning.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom σ.hom) (D.torusPoint t)) := by
    have h := congrArg (fun f : D.pinning.torus.toGrp ⟶ D.group => D.torusPoint t ≫ f.hom.hom) hσ
    simp only [Grp.comp_hom_hom, ← Category.assoc] at h
    rw [comp_innerIso_hom] at h
    simpa only [rationalPoints.map_apply, D.group.constantPoint_self] using h
  let a := transport D.datum.weightEquiv (weylAction D.pinning.inclusion n)⁻¹
  have hchar : rationalPoints.map (CommGroupScheme.groupHom σ.hom) (D.torusPoint t) =
      D.torusPoint (t.comp a.toLinearMap.toAddMonoidHom.toMultiplicative) := by
    apply D.pinning.isSplitTorus.eq_of_characterValues_eq
    intro χ
    rw [characterValues_map_groupHom, D.characterValues_torusPoint,
      D.characterValues_torusPoint]
    change _ = (t (ofAdd (D.datum.weightEquiv ((weylAction D.pinning.inclusion n)⁻¹
      (D.datum.weightEquiv.symm (D.datum.weightEquiv χ))))) : ℂ)
    rw [LinearEquiv.symm_apply_apply]
    rfl
  simp only [PinnedDualGroup.torusEmbedding, MonoidHom.comp_apply]
  rw [← map_inv, ← map_mul, ← map_mul, hconj, hchar]

/-- On the complex points, the matrix normalizer condition detects the algebraic one.
Surjectivity of `torusPoint` identifies the entire group of torus points. -/
private theorem normalizes_iff (n : rationalPoints D.group) :
    D.matrix n ∈ Subgroup.normalizer (Set.range D.torusEmbedding) ↔
      n ∈ normalizerPoints D.pinning.inclusion := by
  have mem (y : rationalPoints D.group) : D.matrix y ∈ Set.range D.torusEmbedding ↔
      y ∈ (SubgroupFunctor.range D.pinning.inclusion).carrier (Over.mk (𝟙 _)) := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨D.torusPoint t, D.matrix_injective ht⟩
    · intro hy
      obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hy
      obtain ⟨t, rfl⟩ := D.torusPoint_surjective s
      exact ⟨t, rfl⟩
  have hle : D.torusEmbedding.range ≤ D.matrix.range := by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  have heq : D.torusEmbedding.range.comap D.matrix =
      (SubgroupFunctor.range D.pinning.inclusion).carrier (Over.mk (𝟙 _)) :=
    Subgroup.ext mem
  change n ∈ (Subgroup.normalizer (D.torusEmbedding.range : Set _)).comap D.matrix ↔ _
  rw [Subgroup.comap_normalizer_eq_of_le_range hle, heq,
    (normalizerPointsInfiniteField ℂ D.group D.pinning.isConnectedReductive
      D.pinning.torus D.pinning.inclusion
      ⟨D.pinning.isSplitTorus, D.pinning.isMaximalTorus.2.1⟩).1]

/-- For any matrix normalizing the pinned torus in the ambient group, the induced
lattice map and each coreflection belong to the same finite group. -/
private theorem action_of_normalizer (g : ComplexGL L.n) (hg : (g, (1 : W)) ∈ L.group)
    (hn : g ∈ Subgroup.normalizer (Set.range D.torusEmbedding)) (i : I) :
    let Y := cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    ∃ a : Y ≃ₗ[ℤ] Y, IsOfFinOrder (P.coreflection i * a) ∧ ∀ t : SplitDual F K T,
      g * D.torusEmbedding t * g⁻¹ =
        D.torusEmbedding (t.comp a.toLinearMap.toAddMonoidHom.toMultiplicative) := by
  change g ∈ L.dual at hg
  rw [D.dual_eq] at hg
  obtain ⟨x, rfl⟩ := hg
  let n : normalizerPoints D.pinning.inclusion := ⟨x, (normalizes_iff D x).mp hn⟩
  refine ⟨transport D.datum.weightEquiv (weylAction D.pinning.inclusion n)⁻¹, ?_,
    conj_torus D n⟩
  let : Smooth D.group.X.hom := D.pinning.isConnectedReductive.smooth
  let : Finite (weylImage D.pinning.inclusion) := splitTorusWeylImageFinite ℂ D.group
    D.pinning.torus D.pinning.isSplitTorus D.pinning.inclusion D.pinning.isMaximalTorus.2.1
  obtain ⟨m, hm⟩ := D.pinning.isRootDatum.exists_reflectionRepresentative
    (D.datum.indexEquiv.symm i)
  let r : weylImage D.pinning.inclusion := ⟨_, m, hm⟩
  let s : weylImage D.pinning.inclusion := ⟨_, n, rfl⟩
  rw [← transport_reflection D i, ← map_mul]
  exact (transport D.datum.weightEquiv).isOfFinOrder
    ((weylImage D.pinning.inclusion).subtype.isOfFinOrder (isOfFinOrder_of_finite (r * s⁻¹)))

private theorem lift_reflection (i : I) :
    ∃ g : ComplexGL L.n, (g, (1 : W)) ∈ L.group ∧
      g ∈ Subgroup.normalizer (Set.range D.torusEmbedding) ∧ ∀ t : SplitDual F K T,
      g * D.torusEmbedding t * g⁻¹ =
        D.torusEmbedding (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative) := by
  obtain ⟨n, hn⟩ := D.pinning.isRootDatum.exists_reflectionRepresentative
    (D.datum.indexEquiv.symm i)
  refine ⟨D.matrix n, D.matrix_mem_group n, (normalizes_iff D n).mpr n.2, fun t => ?_⟩
  rw [conj_torus, hn, RootPairing.reflection_inv, transport_reflection]

end Pinned

section Lattices

variable {I J X Y XH YH : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup XH] [AddCommGroup YH]
  (P : RootPairing I ℤ X Y) (Q : RootPairing J ℤ XH YH) (ℓ : YH →+ Y)

/-- Positive coroot compatibility implies compatibility for either sign. -/
private theorem coroot_image (b : Q.Base)
    (hp : ∀ j, b.IsPos j → ∃ i, ℓ (Q.coroot j) = P.coroot i) (j : J) :
    ∃ i, ℓ (Q.coroot j) = P.coroot i := by
  rcases RootPairing.Base.IsPos.or_neg b j with h | h
  · exact hp j h
  obtain ⟨i, hi⟩ := hp (Q.reflectionPerm j j) h
  rw [Q.coroot_reflectionPerm, Q.coreflection_apply_self, map_neg] at hi
  obtain ⟨k, hk⟩ := P.neg_mem_range_coroot_iff.mp ⟨i, hi.symm⟩
  exact ⟨k, hk.symm⟩

include P in
/-- Both actions are computed on the same matrix torus. Its complex points separate
cocharacters, so the comparison holds on the lattices. -/
private theorem intertwine {n : ℕ}
    (jG : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (jH : (Multiplicative YH →* ℂˣ) →* ComplexGL n) (hinj : Function.Injective jH)
    (ht : ∀ t : Multiplicative Y →* ℂˣ, jH (t.comp ℓ.toMultiplicative) = jG t)
    (g : ComplexGL n) (a : Y ≃ₗ[ℤ] Y) (j : J)
    (hG : ∀ t, g * jG t * g⁻¹ = jG (t.comp a.toLinearMap.toAddMonoidHom.toMultiplicative))
    (hH : ∀ t, g * jH t * g⁻¹ =
      jH (t.comp (Q.coreflection j).toLinearMap.toAddMonoidHom.toMultiplicative)) :
    ∀ y, a (ℓ y) = ℓ (Q.coreflection j y) := by
  intro y
  apply DualTits.eq_of_forall_dual P
  intro t
  have h := hG t
  rw [← ht, ← ht, hH] at h
  exact DFunLike.congr_fun (hinj h.symm) (ofAdd y)

/-- The product fixes the common coroot and translates each `ℓ y` by a multiple of
that coroot. Finite order forces the multiple to vanish, even in central directions. -/
private theorem pairing_eq (i : I) (j : J) (hij : ℓ (Q.coroot j) = P.coroot i)
    (a : Y ≃ₗ[ℤ] Y) (hfin : IsOfFinOrder (P.coreflection i * a))
    (ha : ∀ y, a (ℓ y) = ℓ (Q.coreflection j y)) (y : YH) :
    P.root' i (ℓ y) = Q.root' j y := by
  let p := P.coreflection i * a
  let d := Q.root' j y - P.root' i (ℓ y)
  have hfix : p (P.coroot i) = P.coroot i := by
    unfold p
    rw [← hij, LinearEquiv.mul_apply, ha, Q.coreflection_apply_self,
      map_neg, hij, map_neg, P.coreflection_apply_self, neg_neg]
  have hstep : p (ℓ y) = ℓ y + d • P.coroot i := by
    change P.coreflection i (a (ℓ y)) = _
    rw [ha, Q.coreflection_apply, map_sub, map_zsmul, hij, map_sub, map_smul,
      P.coreflection_apply_self, P.coreflection_apply]
    unfold d
    module
  have hp (m : ℕ) : (p ^ m) (ℓ y) = ℓ y + (m : ℤ) • (d • P.coroot i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_smul, map_smul, hfix, hstep]
      simp only [Nat.cast_succ, add_smul, one_smul]
      abel
  obtain ⟨m, hm, he⟩ := hfin.exists_pow_eq_one
  change p ^ m = 1 at he
  have hz := hp m
  rw [he] at hz
  change ℓ y = ℓ y + (m : ℤ) • (d • P.coroot i) at hz
  have hz := add_left_cancel ((hz.symm).trans (add_zero (ℓ y)).symm)
  have h := congrArg (P.root' i) hz
  have htwo : P.root' i (P.coroot i) = 2 := P.root_coroot_two i
  simp only [map_zero, map_smul, smul_eq_mul, htwo] at h
  have hd := (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr hm.ne')
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (by norm_num))).symm

end Lattices
end RootCorrespondence

open RootCorrespondence

/-- Langlands–Shelstad, §1.3, for the fixed Weil transfer data. -/
theorem endoscopicRootCorrespondence : EndoscopicRootCorrespondenceStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH hd j
  obtain ⟨jG, xG, Ĝ, -, hjG, -, hG, hc⟩ := hd.dualG
  obtain ⟨xH, hconn, Ĥ, -, hjH, -, hH⟩ := hd.dualH
  obtain ⟨i, hij⟩ := coroot_image dG.toSplitPinning.rootDatum dH.toSplitPinning.rootDatum
    ℓ dH.toSplitPinning.base (fun k hk => by
      obtain ⟨l, -, hl⟩ := hc.positive k hk
      exact ⟨l, hl⟩) j
  refine ⟨i, hij, ?_⟩
  have hr : Set.range jG = Set.range jH := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, hc.torus t⟩
    · rintro _ ⟨t, rfl⟩
      apply hG.1.centralizer_le _ (D.le (hH.1.torus_mem t))
      intro s
      rw [← hc.torus, ← map_mul, ← map_mul]
      exact congrArg jH (mul_comm t _)
  obtain ⟨g, hg, hn, hactH⟩ := lift_reflection Ĥ j
  have hnG : g ∈ Subgroup.normalizer (Set.range jG) := by
    rw [hr, hjH]
    exact hn
  subst jG jH
  obtain ⟨a, hfin, hactG⟩ := action_of_normalizer Ĝ g (D.le hg) hnG i
  exact pairing_eq dG.toSplitPinning.rootDatum dH.toSplitPinning.rootDatum ℓ i j hij a hfin
    (intertwine dG.toSplitPinning.rootDatum dH.toSplitPinning.rootDatum ℓ Ĝ.torusEmbedding Ĥ.torusEmbedding
      hH.1.injective hc.torus g a j hactG hactH)

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- The base change of an affine group scheme is affine. -/
private local instance torusTransportBaseChangeIsAffineHom {F K : Type u} [Field F] [Field K]
    [Algebra F K] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- `EndoscopicRootCorrespondenceStatement` implies `DeltaZeroTorusTransportStatement`. -/
theorem deltaZeroTorusTransportReduction : DeltaZeroTorusTransportReductionStatement.{u} := by
  intro hroot F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hd γH γG c c' hreg hc hc' hcT hcT' hcH hcH' h h' hy hy'
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hG := hd.reductive
  have hHr := hd.reductiveH
  have : Smooth H.X.hom := hHr.smooth
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨g, e, gH, eH, he, heH, hadm⟩ := hc.admissible
  obtain ⟨g', e', gH', eH', he', heH', hadm'⟩ := hc'.admissible
  have hiH : IsMaximalTorus c.inclusionH :=
    conjugatingIsoMaximalTorus F K H hHr dH c.torusH c.inclusionH gH eH heH
  have hiH' : IsMaximalTorus c'.inclusionH :=
    conjugatingIsoMaximalTorus F K H hHr dH c'.torusH c'.inclusionH gH' eH' heH'
  set y := coverPoints F K a₀ h
  set y' := coverPoints F K a₀ h'
  have hx : coverPoints F K a₀ (h' * h⁻¹) = y' * y⁻¹ := by rw [map_mul, map_inv]
  -- the isomorphism `φ : T ≅ T'`
  obtain ⟨φ, hφ⟩ := exists_torusIso_of_centralizer (K := K) c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal γG y y' c.image c'.image hy hy' hcT hcT'
  -- the isomorphism `φ_sc : T_sc ≅ T'_sc`
  obtain ⟨φsc, hφsc⟩ := exists_scTorusIso_of_conj (K := K) a₀ c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal (h' * h⁻¹)
    (by
      rw [hx]
      exact exists_conj_eq_of_centralizer c.inclusion c'.inclusion (GaloisPoint.extend F K G γG)
        y y' (GaloisPoint.extend F K c.torus.toGrp c.image)
        (GaloisPoint.extend F K c'.torus.toGrp c'.image) hy hy' hcT)
    (by
      rw [hx]
      exact conj_inv_conjugate_mem_range c.inclusion c'.inclusion γG y y' c.image c'.image hy hy'
        hcT hcT')
  -- the isomorphism `ψ : T_H ≅ T'_H`
  obtain ⟨ψ, hψ, hψpt⟩ := exists_torusHIso_of_centralizer (K := K) c.inclusionH hiH
    c'.inclusionH hiH' γH c.point c'.point hc.point hc'.point hcH
  refine ⟨φ, φsc, ψ, ⟨hy, hy', ?_, hφsc, ?_, hψ, hψpt⟩⟩
  · intro t
    rw [hx]
    exact hφ t
  -- `φ ∘ f = f' ∘ ψ`: the Weyl argument over `K`
  have hiGK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom.left := hiGK.2.1
  have : IsClosedImmersion c'.inclusion.hom.hom.left := c'.isMaximal.2.1
  have : Mono c'.inclusion.hom.hom := Over.mono_of_mono_left _
  -- the map `L : T̄_H → T̄` of split tori
  let Lm : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ e.inv
  let Lm' : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding ≫ e'.inv
  have hLy : ∀ y₀, ℓ y₀ = y₀ ≫ Lm := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫
      e.inv
    rw [← Category.assoc eH.hom, ← Category.assoc y₀, hadm y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLy' : ∀ y₀, ℓ y₀ = y₀ ≫ Lm' := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eH'.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding ≫ e'.inv
    rw [← Category.assoc eH'.hom, ← Category.assoc y₀, hadm' y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLL : Lm = Lm' := IsSplitTorus.hom_ext_of_cocharacters_over_field
    dH.toSplitPinning.isSplitTorus (fun y₀ => (hLy y₀).symm.trans (hLy' y₀))
  have hcorr : ∀ j, ∃ a, dH.toSplitPinning.rootDatum.coroot j ≫ Lm =
        dG.toSplitPinning.rootDatum.coroot a ∧
      ∀ y₀ : cocharacterLattice dH.toSplitPinning.torus,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root a) (y₀ ≫ Lm) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y₀ := by
    intro j
    obtain ⟨a, h1, h2⟩ := hroot F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hd j
    exact ⟨a, by rw [← hLy, h1], fun y₀ => by rw [← hLy, h2]⟩
  have hf : eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
      Lm ≫ e.hom := by
    simp only [Lm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hf' : eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding =
      Lm ≫ e'.hom := by
    rw [hLL]
    simp only [Lm', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- `φ` and `ψ` over `K`
  have hφK := (baseChange_innerIso_eq_of_points (K := K) c.isMaximal.1 c.inclusion c'.inclusion
    φ.hom (y' * y⁻¹) hφ).symm
  have hψK : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusionH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← hψ, Functor.map_comp]
    rfl
  -- the points `δ_H` and `γ_T` over `K`
  have hδ : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) := by
    apply (basePoints F K c.torus.toGrp).injective
    change basePoints F K c.torus.toGrp
      ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          (CommGroupScheme.groupHom c.embedding)).hom.hom) = _
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      affinePointsTarget_galoisExtend]
    rfl
  -- `φ(γ_T) = γ_{T'}` on `K`-points
  have hφγ : affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ c.image) = GaloisPoint.extend F K _ c'.image := by
    apply (cancel_mono c'.inclusion.hom.hom).mp
    have h1 := hφ (GaloisPoint.extend F K _ c.image)
    change torusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) _ =
      torusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) _
    rw [h1, ← hy, ← hy']
    group
  -- `f'(ψ(δ_H)) = γ_{T'}` on `K`-points
  have hψγ : affinePointsTarget c.torusH.toGrp
      (CommGroupScheme.groupHom (ψ.hom ≫ c'.embedding)) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ c.point) = GaloisPoint.extend F K _ c'.image := by
    rw [affinePointsTarget_galoisExtend]
    congr 1
    change affinePointsTarget c'.torusH.toGrp (CommGroupScheme.groupHom c'.embedding)
      (CommAlgCat.of F F)
      (affinePointsTarget c.torusH.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F)
        c.point) = _
    rw [hψpt]
    rfl
  have hfix : (basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      (CommGroupScheme.groupHom
        (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding)).hom.hom =
      (basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
        (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ).hom).hom.hom := by
    apply (basePoints F K c'.torus.toGrp).injective
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
      basePoints_comp_baseChange_groupHom, basePoints_comp_baseChange_groupHom,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hφγ, hψγ]
  -- the centralizer of `γ_T` in `G(K)` lies in `T(K)`
  have hcent : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) =
        ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h1 := (commute_iff_basePoints c.inclusion (GaloisPoint.extend F K _ c.image)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    have h2 := (mem_range_iff_basePoints c.inclusion (basePoints F K G x)).mp (hcT _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  have hweyl := comp_eq_comp_of_weyl dG.toSplitPinning.inclusion
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusion)
    dH.toSplitPinning.inclusion
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusionH)
    dH.toSplitPinning.isConnectedReductive dH.toSplitPinning.isMaximalTorus
    dH.toSplitPinning.isSplitTorus dG.toSplitPinning.isSplitTorus
    dH.toSplitPinning.rootDatum dH.toSplitPinning.isRootDatum
    dG.toSplitPinning.rootDatum dG.toSplitPinning.isRootDatum Lm hcorr e e' eH eH'
    ((basePoints F K G).symm g) ((basePoints F K G).symm g')
    ((basePoints F K H).symm gH) ((basePoints F K H).symm gH')
    (IsConjugatingIso.groupHom_comp_baseChange_eq he)
    (IsConjugatingIso.groupHom_comp_baseChange_eq he')
    (IsConjugatingIso.groupHom_comp_baseChange_eq heH)
    (IsConjugatingIso.groupHom_comp_baseChange_eq heH')
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding) hf hf'
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)
    ((basePoints F K G).symm (y' * y⁻¹)) hφK
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ) hψK
    ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image)) hcent
    ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point)) hδ hfix
  -- descend the equality along the faithful base change
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply Additive.toMul.injective
  apply (GroupScheme.baseChange (algebraBaseMap F K)).map_injective
  change CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (c.embedding ≫ φ.hom)) =
    CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (ψ.hom ≫ c'.embedding))
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg _ hweyl

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
