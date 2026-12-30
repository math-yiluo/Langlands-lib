import Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingTransport
import Langlands.Endoscopy.TransferFactor.WeilZRegular

/-! # The geometric image class of a strongly regular choice -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.ZTransferData

universe u

/-- Two conjugations relating the tori and an identification of the two endoscopic
tori over `H` give a conjugation relating the corresponding image maps. -/
private theorem weyl_image {k : Type u} [Field k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {T S U V : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) (j : S.toGrp ⟶ G) (a : U.toGrp ⟶ H) (b : V.toGrp ⟶ H)
    (hH : IsConnectedReductive H) (ha : IsMaximalTorus a)
    (hU : IsSplitTorus U.toGrp) (hT : IsSplitTorus T.toGrp)
    {J : Type u} (P : RootDatum J (characterLattice U) (cocharacterLattice U))
    (hP : IsRootDatumOf a P)
    {I : Type*} (R : RootDatum I (characterLattice T) (cocharacterLattice T))
    (hR : IsRootDatumOf i R) (f : U ⟶ T) (f' : V ⟶ S)
    (hcorr : ∀ r, ∃ s, P.coroot r ≫ f = R.coroot s ∧
      ∀ y : cocharacterLattice U, R.toLinearMap (R.root s) (y ≫ f) = P.toLinearMap (P.root r) y)
    (e : T ≅ S) (eH : U ≅ V) (ψ : U ≅ V)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
    (gH : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
    (he : CommGroupScheme.groupHom e.hom ≫ j = i ≫ (G.innerIso g).hom)
    (heH : CommGroupScheme.groupHom eH.hom ≫ b = a ≫ (H.innerIso gH).hom)
    (hψ : CommGroupScheme.groupHom ψ.hom ≫ b = a)
    (hf : eH.hom ≫ f' = f ≫ e.hom) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X,
      CommGroupScheme.groupHom (ψ.hom ≫ f') ≫ j =
        CommGroupScheme.groupHom f ≫ i ≫ (G.innerIso x).hom := by
  have hσ : IsNormalizingPoint a gH⁻¹ (ψ ≪≫ eH.symm) := by
    have hi := groupHom_inv_comp_eq_of_comp_eq eH b a gH heH
    change a ≫ _ = CommGroupScheme.groupHom ψ.hom ≫ CommGroupScheme.groupHom eH.inv ≫ a
    rw [hi, ← Category.assoc, hψ]
  obtain ⟨n, θ, hn, hθ⟩ := exists_normalizingPoint_comp_eq_of_coroots hH a ha hU hT i
    P hP R hR f hcorr hσ
  have hk : ψ.hom ≫ f' = f ≫ θ.hom ≫ e.hom := by
    rw [← Category.assoc f, ← hθ]
    change _ = (ψ.hom ≫ eH.inv) ≫ f ≫ e.hom
    rw [← hf, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨g * n, ?_⟩
  have hn' : i ≫ (G.innerIso n).hom = CommGroupScheme.groupHom θ.hom ≫ i := hn
  rw [hk, groupHom_comp_groupHom, groupHom_comp_groupHom, innerIso_mul_hom]
  simp only [Category.assoc, he]
  rw [← Category.assoc (CommGroupScheme.groupHom θ.hom) i, ← hn', Category.assoc]

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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

attribute [local instance] admissibleTransportBaseChangeIsAffineHom

/-- For admissible choices at a strongly regular point, the corresponding image
in the quasi-split form is geometrically conjugate to that of any admissible
embedding at the same endoscopic point. -/
theorem conjugate_image
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {S TH : CommGroupScheme (Spec (CommRingCat.of F))} {iS : S.toGrp ⟶ G}
    {iH : TH.toGrp ⟶ H} (hiH : IsMaximalTorus iH) {f : TH ⟶ S}
    (hf : IsAdmissibleEmbedding dG dH ℓ iS iH f)
    {δH : affinePoints TH.toGrp (CommAlgCat.of F F)}
    (hδH : affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH = γH)
    {δS : affinePoints S.toGrp (CommAlgCat.of F F)}
    (hδS : affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH = δS)
    : ∃ x : affinePoints G (CommAlgCat.of F K),
        x * GaloisPoint.extend F K G c.imageInG * x⁻¹ =
          affinePointsTarget S.toGrp iS (CommAlgCat.of F K) (GaloisPoint.extend F K _ δS) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hG := hd.reductive
  have hHr := hd.reductiveH
  have : Smooth H.X.hom := hHr.smooth
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨gc, ec, gHc, eHc, hec, heHc, hadmc⟩ := hc.admissible
  obtain ⟨gf, ef, gHf, eHf, hef, heHf, hadmf⟩ := hf
  have hiHc : IsMaximalTorus c.inclusionH :=
    conjugatingIsoMaximalTorus.{u} F K H hHr dH c.torusH c.inclusionH gHc eHc heHc
  have hcH := Weil.endoscopicCentralizerLeTorus.{u} F K W L aL D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH γG c hreg hc
  -- Identify the endoscopic tori over `H`, preserving the chosen point.
  obtain ⟨ψ, hψ, hψpt⟩ := exists_torusHIso_of_centralizer (K := K) c.inclusionH hiHc iH hiH γH
    c.point δH hc.point hδH hcH
  have hiHK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) :=
    (maximalTorusBaseChange F K H c.torusH c.inclusionH hiHc.1 hiHc.2.1).1 hiHc
  have hHK := hHr.baseChange_fieldPoint (algebraBaseMap F K)
  have hTHK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torusH hiHc.1
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torus c.isMaximal.1
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence K _ hHK _ hTHK _ hiHK
  have hcorr := exists_coroot_eq_of_isQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd hc P hP
  -- Admissibility identifies the two maps on pinned tori.
  let Lc : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eHc.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ ec.inv
  let Lf : dH.toSplitPinning.torus ⟶ dG.toSplitPinning.torus :=
    eHf.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ ef.inv
  have hLc : ∀ y₀, ℓ y₀ = y₀ ≫ Lc := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eHc.hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ ec.inv
    rw [← Category.assoc eHc.hom, ← Category.assoc y₀, hadmc y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLf : ∀ y₀, ℓ y₀ = y₀ ≫ Lf := by
    intro y₀
    change ℓ y₀ = y₀ ≫ eHf.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ ef.inv
    rw [← Category.assoc eHf.hom, ← Category.assoc y₀, hadmf y₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hLL : Lc = Lf := IsSplitTorus.hom_ext_of_cocharacters_over_field
    dH.toSplitPinning.isSplitTorus (fun y₀ => (hLc y₀).symm.trans (hLf y₀))
  -- Compare the tori through their pinned models over `K`.
  let e' : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S := ec.symm ≪≫ ef
  let eH' : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH := eHc.symm ≪≫ eHf
  have hec' := IsConjugatingIso.groupHom_comp_baseChange_eq hec
  have hef' := IsConjugatingIso.groupHom_comp_baseChange_eq hef
  have heHc' := IsConjugatingIso.groupHom_comp_baseChange_eq heHc
  have heHf' := IsConjugatingIso.groupHom_comp_baseChange_eq heHf
  have he' : CommGroupScheme.groupHom e'.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map iS =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm gf * ((basePoints F K G).symm gc)⁻¹)).hom := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq ec
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)
      dG.toSplitPinning.inclusion _ hec'
    rw [innerIso_mul_hom]
    change CommGroupScheme.groupHom ec.inv ≫ CommGroupScheme.groupHom ef.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map iS = _
    rw [hef', ← Category.assoc, h1, Category.assoc]
  have heH' : CommGroupScheme.groupHom eH'.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map iH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso
          ((basePoints F K H).symm gHf * ((basePoints F K H).symm gHc)⁻¹)).hom := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq eHc
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)
      dH.toSplitPinning.inclusion _ heHc'
    rw [innerIso_mul_hom]
    change CommGroupScheme.groupHom eHc.inv ≫ CommGroupScheme.groupHom eHf.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map iH = _
    rw [heHf', ← Category.assoc, h1, Category.assoc]
  have hff : eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ e'.hom := by
    have h2 : eHf.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
        Lf ≫ ef.hom := by
      simp only [Lf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (eHc.inv ≫ eHf.hom) ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding ≫ ec.inv ≫ ef.hom
    rw [Category.assoc, h2, ← hLL]
    simp only [Lc, Category.assoc, Iso.inv_hom_id_assoc]
  have hψK : CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map iH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← hψ, Functor.map_comp]
    rfl
  -- Evaluate the first embedding at the chosen point over `K`.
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
  -- `f(ψ(δ_H)) = δ_S` on `K`-points
  have hψγ : affinePointsTarget c.torusH.toGrp
      (CommGroupScheme.groupHom (ψ.hom ≫ f)) (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ c.point) = GaloisPoint.extend F K _ δS := by
    rw [affinePointsTarget_galoisExtend]
    congr 1
    change affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F)
      (affinePointsTarget c.torusH.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F)
        c.point) = _
    rw [hψpt, hδS]
  have hweyl := weyl_image
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map iS)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map iH)
    ?hHK ?hiHK ?hTHK ?hTK P ?hP c.rootDatum ?hR
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) ?hcorr e' eH'
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso ψ)
    ((basePoints F K G).symm gf * ((basePoints F K G).symm gc)⁻¹)
    ((basePoints F K H).symm gHf * ((basePoints F K H).symm gHc)⁻¹)
    ?he' ?heH' ?hψK ?hff
  case hHK => exact hHK
  case hiHK => exact hiHK
  case hTHK => exact hTHK
  case hTK => exact hTK
  case hP => exact hP
  case hR => exact hc.rootDatum
  case hcorr => exact hcorr
  case he' => exact he'
  case heH' => exact heH'
  case hψK => exact hψK
  case hff => exact hff
  obtain ⟨x, hx⟩ := hweyl
  obtain ⟨y, rfl⟩ := (basePoints F K G).symm.surjective x
  refine ⟨y, ?_⟩
  have hval := congrArg (fun m : (GroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH.toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G => basePoints F K G
    ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
      m.hom.hom)) hx
  simp only [Grp.comp_hom_hom] at hval
  rw [← Category.assoc, ← Category.assoc, hδ, Functor.mapIso_hom, ← Functor.map_comp,
    basePoints_comp_baseChange, basePoints_comp_baseChange_groupHom,
    MulEquiv.apply_symm_apply, hψγ, ← Grp.comp_hom_hom, basePoints_comp_baseChange_innerIso,
    MulEquiv.apply_symm_apply, affinePointsTarget_galoisExtend] at hval
  exact hval.symm

end Langlands.Endoscopy.TransferFactor.Weil.ZTransferData
