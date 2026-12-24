import Langlands.Endoscopy.TransferFactor.WeilChoiceCentralizerProof
import Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof
import Langlands.GroupScheme.Reductive.RegularCentralizerNormalizerProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof

/-! # The centralizer of `γ_H` lies in `T_H`, Weil-type group (proof)

This module proves `Weil.EndoscopicCentralizerLeTorusStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`): for the data of
`Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G` and an admissible choice `c` for
`(γ_H, γ_G)`, the centralizer of `γ_H` in `H(K)` lies in `T_H(K)` (Langlands–Shelstad, *On the
definition of transfer factors*, §1.3). The argument is the one of `endoscopicCentralizerReduction`
(module `Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof`), with its three
hypotheses supplied by `regularCentralizerNormalizer`, `conjugatingIsoMaximalTorus` and
`conjugatingIsoRoots`, and the centralizer of `γ_T` by `Weil.choiceCentralizerLeTorus`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

section Transported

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
  {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
  {c : QuasiSplitChoice F K L G H}

open Multiplicative in
/-- For the data of `Weil.IsQuasiSplitTransferData` and an admissible choice, the transport of
cocharacters `X_*(T_{dH}) → X_*(T_K)` along a conjugating isomorphism is injective and carries
every coroot of the pinning of `H` to a coroot of `T` coming from `H` (the Weil-type form of
`transported_coroots`). -/
theorem transported_coroots
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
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

end Langlands.Endoscopy.TransferFactor.Weil
