import Langlands.Endoscopy.TransferFactor.DeltaIIITwoTransport
import Langlands.Endoscopy.TransferFactor.TorusIsoTransport
import Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport

/-! # Langlands–Shelstad Theorem 3.7.A, transport step, Weil-type group: choices along `φ`

This module proves `Weil.DeltaZeroAlongTransportReductionStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements`) as the theorem
`Weil.deltaZeroAlongTransportReduction`: the transport of `Δ_I Δ_III₁`
(`Weil.DeltaIDeltaIIIOneTransportStatement`) and the cocycle property of the functions `a` of
Langlands–Shelstad §3.5 (`Weil.DeltaIIITwoChoiceCocycleClassStatement`) imply the step
`Weil.DeltaZeroAlongTransportStatement`. All remaining choices of `c` (`a`-data, χ-data, `s_T`,
root data with bases, the embedding `T̂ → Ĝ`, the root homomorphisms) are carried to the torus `T'`
of `c'` along an isomorphism `φ : T ≅ T'` satisfying `IsChoiceTransport`. The lemmas
`IsChoiceTransport.*` compute the roots, character values and the factors `Δ_II`, `Δ_IV` of the
transported choices.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor

universe u

section Lattice

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))}

theorem cocharacterMap_hom_apply (φ : T ≅ T')
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    cocharacterMap F K φ.hom ν = splitCocharactersCongr K φ ν := rfl

theorem dualCongr_splitCocharactersCongr (φ : T ≅ T')
    (t : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ) :
    dualCongr (splitCocharactersCongr K φ) t =
      t.comp (cocharacterMap F K φ.inv).toMultiplicative := by
  refine MonoidHom.ext fun b' => ?_
  rfl

theorem dualCongr_comp_cocharacterMap (φ : T ≅ T')
    (t : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ) :
    (dualCongr (splitCocharactersCongr K φ) t).comp (cocharacterMap F K φ.hom).toMultiplicative =
      t := by
  refine MonoidHom.ext fun b => ?_
  change dualCongr (splitCocharactersCongr K φ) t
    (ofAdd (splitCocharactersCongr K φ (toAdd b))) = t b
  rw [dualCongr_apply_ofAdd]
  rfl

end Lattice

section Cocycle

variable {W : Type u} [Group W] {Γ : Type*} [Group Γ] (q : W →* Γ) {Y Y' : Type*}
  [AddCommGroup Y] [AddCommGroup Y'] {ρY : Representation ℤ Γ Y} {ρY' : Representation ℤ Γ Y'}
  (eY : Y ≃+ Y')

theorem dualAct_dualCongr (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b)) (w : W)
    (t : Multiplicative Y →* ℂˣ) :
    dualAct q ρY' w (dualCongr eY t) = dualCongr eY (dualAct q ρY w t) := by
  refine MonoidHom.ext fun b' => ?_
  obtain ⟨b, hb⟩ := eY.surjective (toAdd b')
  rw [show b' = ofAdd (eY b) by rw [hb]; rfl, dualCongr_apply_ofAdd]
  change dualCongr eY t (ofAdd (ρY' (q w)⁻¹ (eY b))) = t (ofAdd (ρY (q w)⁻¹ b))
  rw [hY, dualCongr_apply_ofAdd]

theorem IsDualCocycle.transport (hY : ∀ σ b, ρY' σ (eY b) = eY (ρY σ b))
    {c : W → Multiplicative Y →* ℂˣ} (hc : IsDualCocycle q ρY c) :
    IsDualCocycle q ρY' (fun w => dualCongr eY (c w)) := fun w w' => by
  simp only [hc w w', map_mul, dualAct_dualCongr q eY hY]

end Cocycle

section RootDatum

variable {k : Type u} [Field k] {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {J J' : Type*} {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

theorem IsRootDatumOf.pairingTransport {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ H}
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} (e : T ≅ T') (eι : J ≃ J')
    (f : G ≅ H) (h : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i')
    (hP : IsRootDatumOf i P) :
    IsRootDatumOf i'
      (pairingTransport P eι (characterLattice.congr e) (cocharacterLattice.congr e)) := by
  have hQ := hP.torusTransport e f h
  refine ⟨hQ.1, ?_, fun j' => ?_⟩
  · rw [← hQ.2.1]
    ext χ
    constructor
    · rintro ⟨j', rfl⟩
      refine ⟨eι.symm j', ?_⟩
      rw [torusTransportRootDatum_root]
      conv_rhs => rw [← eι.apply_symm_apply j']
      rw [pairingTransport_root]
    · rintro ⟨j, rfl⟩
      exact ⟨eι j, by rw [pairingTransport_root, torusTransportRootDatum_root]⟩
  · obtain ⟨n, σ, hn, hσ⟩ := hQ.2.2 (eι.symm j')
    refine ⟨n, σ, hn, ?_⟩
    rw [hσ]
    apply LinearEquiv.ext
    intro χ'
    obtain ⟨χ, rfl⟩ := (characterLattice.congr e).surjective χ'
    rw [torusTransportRootDatum_reflection]
    conv_rhs => rw [← eι.apply_symm_apply j']
    rw [pairingTransport_reflection]

end RootDatum

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} {γG : affinePoints G (CommAlgCat.of F F)}
  {c c' : QuasiSplitChoice F K L G H} {h h' : affinePoints a₀.cover (CommAlgCat.of F K)}
  {φ : c.torus ≅ c'.torus}
  {φsc : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ≅
    (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus}
  {ψ : c.torusH ≅ c'.torusH}

theorem IsChoiceTransport.baseChange_inclusion
    (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm (coverPoints F K a₀ (h' * h⁻¹)))).hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusion :=
  baseChange_innerIso_eq_of_points c.isMaximal.1 c.inclusion c'.inclusion φ.hom _ ht.torus

theorem IsChoiceTransport.mem_rootFinset (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    (α : splitCharacters F K c.torus) :
    splitCharactersCongr K φ α ∈ rootFinset K c'.inclusion ↔ α ∈ rootFinset K c.inclusion :=
  mem_rootFinset_of_transport φ _ ht.baseChange_inclusion α

theorem IsChoiceTransport.mem_rootFinsetFrom (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    (α : splitCharacters F K c.torus) :
    splitCharactersCongr K φ α ∈ rootFinsetFrom K c'.inclusion c'.inclusionH c'.embedding ↔
      α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding :=
  mem_rootFinsetFrom_of_transport φ ψ _ ht.baseChange_inclusion ht.inclusionH ht.embedding α

omit [IsSepClosure F K] in
theorem IsChoiceTransport.mem_rootFinsetH (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    (α : splitCharacters F K c.torusH) :
    splitCharactersCongr K ψ α ∈ rootFinset K c'.inclusionH ↔ α ∈ rootFinset K c.inclusionH :=
  mem_rootFinset_of_transport ψ (Iso.refl _) (baseChange_comp_of_comp_eq ψ ht.inclusionH) α

omit [IsSepClosure F K] in
theorem IsChoiceTransport.pointImage_point (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ) :
    pointImage ψ.hom c.point = c'.point :=
  ht.point

omit [IsSepClosure F K] in
theorem IsChoiceTransport.pointImage_image (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ) :
    pointImage φ.hom (pointImage c.embedding c.point) =
      pointImage c'.embedding c'.point := by
  rw [← ht.pointImage_point]
  unfold pointImage
  rw [← comp_groupHom_comp, ht.embedding, comp_groupHom_comp]

omit [IsSepClosure F K] in
theorem IsChoiceTransport.image_eq (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ) :
    affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F F)
      c.image = c'.image :=
  ht.pointImage_image

omit [IsSepClosure F K] in
theorem IsChoiceTransport.pointValues_image (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    (x : splitCharacters F K c.torus) :
    pointValues F K c'.torus (pointImage c'.embedding c'.point)
        (ofAdd (splitCharactersCongr K φ x)) =
      pointValues F K c.torus (pointImage c.embedding c.point) (ofAdd x) := by
  rw [← ht.pointImage_image]
  exact pointValues_congr φ _ x

omit [IsSepClosure F K] in
theorem IsChoiceTransport.pointValues_point (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    (x : splitCharacters F K c.torusH) :
    pointValues F K c'.torusH c'.point (ofAdd (splitCharactersCongr K ψ x)) =
      pointValues F K c.torusH c.point (ofAdd x) := by
  rw [← ht.pointImage_point]
  exact pointValues_congr ψ _ x

theorem IsChoiceTransport.deltaIVOf_eq (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    (v : AbsoluteValue F ℝ) :
    deltaIVOf K v c'.inclusion c'.inclusionH c'.embedding c'.point =
      deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point := by
  unfold deltaIVOf
  rw [weylDiscriminant_congr (splitCharactersCongr K φ) v ht.mem_rootFinset ht.pointValues_image,
    weylDiscriminant_congr (splitCharactersCongr K ψ) v ht.mem_rootFinsetH ht.pointValues_point]

theorem IsChoiceTransport.deltaIIOf_eq (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    (ha : IsADatum (characterLattice.galoisRepresentation F K c.torus) (rootFinset K c.inclusion)
      c.aData)
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K c.torus)
      (rootFinset K c.inclusion) c.chi) :
    deltaIIOf K c'.inclusion c'.inclusionH c'.embedding
        (fun α => c.aData ((splitCharactersCongr K φ).symm α))
        (fun α => c.chi ((splitCharactersCongr K φ).symm α)) c'.point =
      deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point := by
  unfold deltaIIOf
  exact deltaII_congr (splitCharactersCongr K φ) (splitCharactersCongr_galois φ)
    ht.mem_rootFinset ht.mem_rootFinsetFrom (fun α => by simp) (fun α => by simp)
    ht.pointValues_image ha hχ (isRationalPoint_pointValues F K c.torus _)

omit [IsSepClosure F K] in
theorem IsChoiceTransport.isConjugatingIso (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    {dH : GaloisPinningData F K H} {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    (hconj : IsConjugatingIso dH c.inclusionH hH eH) :
    IsConjugatingIso dH c'.inclusionH hH
      (eH ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ) := by
  have hcomp : CommGroupScheme.groupHom
        (eH ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusionH =
      CommGroupScheme.groupHom eH.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← ht.inclusionH, Functor.map_comp]
    rfl
  intro t
  rw [hcomp]
  exact hconj t

omit [IsSepClosure F K] in
theorem IsChoiceTransport.dualTorus_comp (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    {dH : GaloisPinningData F K H}
    (eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)
    (t : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ) :
    ((dualCongr (splitCocharactersCongr K φ)).symm t).comp
        (cocharacterTransport dH eH c.embedding).toMultiplicative =
      t.comp (cocharacterTransport dH
        (eH ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ)
          c'.embedding).toMultiplicative := by
  refine MonoidHom.ext fun b => ?_
  change t (ofAdd (splitCocharactersCongr K φ (cocharacterTransport dH eH c.embedding (toAdd b)))) =
    t (ofAdd (cocharacterTransport dH
      (eH ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ) c'.embedding (toAdd b)))
  congr 2
  change (toAdd b ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom =
    toAdd b ≫ (eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map ψ.hom) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding
  simp only [Category.assoc]
  rw [← Functor.map_comp, ht.embedding, Functor.map_comp]

omit [IsSepClosure F K] in
theorem IsChoiceTransport.pair_eq (ht : IsChoiceTransport a₀ γG c c' h h' φ φsc ψ)
    {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} {pair : TorusPairingFamily F K W}
    (hcorr : Toral.IsTorusCorrespondence F K q art pair) (hT : IsTorus c.torus.toGrp)
    (hT' : IsTorus c'.torus.toGrp)
    (a : W → Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ)
    (ha : IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus) a) :
    pair c'.torus (fun w => dualCongr (splitCocharactersCongr K φ) (a w))
        (Abelianization.of c'.image) =
      pair c.torus a (Abelianization.of c.image) := by
  have hb := ha.transport q (splitCocharactersCongr K φ) (splitCocharactersCongr_galois φ)
  have hn := hcorr.natural c.torus c'.torus hT hT' φ.hom _ hb
  simp only [dualCongr_comp_cocharacterMap] at hn
  have := DFunLike.congr_fun hn (Abelianization.of c.image)
  rw [MonoidHom.comp_apply, Abelianization.map_of, ht.image_eq] at this
  exact this.symm

end Choice

section Range

variable {I I' X X' Y Y' : Type*} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y]
  [AddCommGroup Y'] (P : RootPairing I ℤ X Y) (eι : I ≃ I') (eX : X ≃+ X') (eY : Y ≃+ Y')

theorem range_pairingTransport_root :
    Set.range (pairingTransport P eι eX eY).root = eX '' Set.range P.root := by
  ext x
  constructor
  · rintro ⟨i', rfl⟩
    refine ⟨P.root (eι.symm i'), ⟨_, rfl⟩, ?_⟩
    rw [← pairingTransport_root P eι eX eY, Equiv.apply_symm_apply]
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨eι i, pairingTransport_root P eι eX eY i⟩

end Range

namespace Weil

/-- The reduction of the step `Weil.DeltaZeroAlongTransportStatement`: all remaining choices of `c`
are carried to the embedding data of `c'` along `φ`. -/
theorem deltaZeroAlongTransportReduction :
    Weil.DeltaZeroAlongTransportReductionStatement.{u} := by
  intro hDI hcls F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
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

end Langlands.Endoscopy.TransferFactor
