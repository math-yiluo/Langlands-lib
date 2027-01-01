import Langlands.Endoscopy.TransferFactor.ArchZExtension
import Langlands.Endoscopy.TransferFactor.ArchInnerTransitivityProof
import Langlands.Endoscopy.TransferFactor.WeilZRegular

/-! # Lifting and descent for archimedean relative factors -/

noncomputable section

section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.ZTransferData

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

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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

end Langlands.Endoscopy.TransferFactor.Arch.Weil.ZTransferData

end

section

open Langlands.Endoscopy.TransferFactor.Weil.ZTransferData (regular_lift eq_of_conj)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.ZTransferData

open Langlands.Endoscopy.TransferFactor.Weil.Inner
  (sc centralizerLeTorus_of_inner cochain_difference pts)
open Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G G' H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
  {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
  {u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
  {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G' (CommAlgCat.of F F)}
  {c c' b b' : QuasiSplitChoice F K L G H} {U V : CommGroupScheme (Spec (CommRingCat.of F))}

omit [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    [IsAffineHom G'.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The image of the central difference of two cochains in the cover lies in
any preimage torus. -/
private theorem central_coordinate (hG : IsConnectedReductive G)
    (a : AlgebraicFundamentalGroup.Choice F G)
    {v v' : (K ≃ₐ[F] K) → affinePoints a.cover (CommAlgCat.of F K)}
    (hv : IsInnerTwistCochain F K a ψ v) (hv' : IsInnerTwistCochain F K a ψ v')
    (σ : K ≃ₐ[F] K) : ∃ t, scTorusPoints F K a t = v' σ * (v σ)⁻¹ := by
  have hm : coverPoints F K a (v' σ * (v σ)⁻¹) ∈ (torusPoints F K a).range := by
    apply TransferFactor.Weil.Inner.mem_torusPoints_of_commute hG a
    intro t
    let x := torusPoints F K a t
    let m := coverPoints F K a (v σ)
    let n := coverPoints F K a (v' σ)
    have he : n * (m⁻¹ * x * m) * n⁻¹ = m * (m⁻¹ * x * m) * m⁻¹ :=
      (hv' σ _).symm.trans (hv σ _)
    rw [map_mul, map_inv]
    change n * m⁻¹ * x = x * (n * m⁻¹)
    calc n * m⁻¹ * x = n * (m⁻¹ * x * m) * n⁻¹ * (n * m⁻¹) := by group
      _ = _ := by rw [he]; group
  obtain ⟨t, ht⟩ := hm
  exact exists_scTorusPoints_eq F K a _ _ ht.symm

/-- Replace a cochain realizing the fixed twist by any other. The differences
of the two torus coordinates cancel in the quotient by the antidiagonal centre. -/
theorem change_cochain (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    {r : ℂ} (hu' : IsInnerTwistCochain F K a₀ ψ u')
    (hr : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH γG γH' γG' r) :
    IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u'
      γH γG γH' γG' r := by
  obtain ⟨c, b, U, l, m, hc, rfl⟩ := hr
  have hc' : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u' γH γH' γG γG'
      c b l m := by
    refine ⟨hu', hc.quotient, hc.choice, hc.choice', ?_⟩
    obtain ⟨w, a, κ, ⟨z, hz, ⟨h, h', x, x', hh, hh', hx⟩, he⟩, hs, hw⟩ := hc.deltaIIIOne
    have hu := hc.twist
    choose y hy using central_coordinate hd.reductive (sc a₀ c) hu hu'
    choose y' hy' using central_coordinate hd.reductive (sc a₀ b) hu hu'
    refine ⟨w, a, κ, ⟨z, hz, ⟨h, h', fun σ => y σ * x σ, fun σ => y' σ * x' σ,
      hh, hh', ?_⟩, he⟩, hs, hw⟩
    intro σ
    have hcentral := cochain_difference hd.reductive a₀ hu hu' σ
    have hcomm := Subgroup.mem_center_iff.mp hcentral
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, hy, (hx σ).1, ← mul_assoc, ← mul_assoc, ← hcomm h]
      group
    · rw [map_mul, hy', (hx σ).2.1, ← mul_assoc, ← mul_assoc, ← hcomm h']
      group
    · have hk : (pts K l (y σ))⁻¹ * pts K m (y' σ) = 1 := by
        rw [← map_inv]
        refine (hc.quotient.kernel _ _).mpr ⟨⟨_, hcentral⟩, ?_, hy' σ⟩
        rw [map_inv, show affinePointsTarget _ (sc a₀ c).scInclusion (CommAlgCat.of F K)
          (y σ) = _ from hy σ]
      rw [(hx σ).2.2, map_mul, map_mul, mul_inv_rev]
      change _ = (pts K l (x σ))⁻¹ * (pts K l (y σ))⁻¹ * (pts K m (y' σ) * pts K m (x' σ))
      rw [mul_assoc, ← mul_assoc (pts K l (y σ))⁻¹, hk, one_mul]
  refine ⟨c, b, U, l, m, hc', ?_⟩
  exact independence_of_pullback v hd hreg hreg' hc hc' (dual_pullback hd hc hc')

/-- The cover conjugator from one side of a witnessed relative factor pins down
any matching lift in the same fibre. -/
theorem unique_lift {Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom Q.X.hom]
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G'} {p : G' ⟶ Q}
    (hz : IsZExtension i p) {g : affinePoints Q (CommAlgCat.of F F)}
    (hg : IsStronglyRegularPoint F K g)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (h : affinePoints a₀.cover (CommAlgCat.of F K))
    (hh : coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (sc a₀ c) (GaloisPoint.extend F K c.torus.toGrp c.image))
    (hγ : affinePointsTarget G' p (CommAlgCat.of F F) γG = g)
    (hγ' : affinePointsTarget G' p (CommAlgCat.of F F) γG' = g)
    (hm : IsImage dG dH ℓ ψ γH γG') : γG = γG' := by
  have hreg := (regular_lift hz hγ hg).1
  have ht := centralizerLeTorus_of_inner hd.reductive (sc a₀ c) ψ hreg c.image h hh
  have hr := isStronglyRegularPoint_imageInG a₀ c ht
  obtain ⟨S, TH, iS, iH, f, δ, x, hf, hδ, hx⟩ := hm
  have hiH : IsMaximalTorus iH := by
    obtain ⟨_, _, gH, eH, _, heH, _⟩ := hf
    exact conjugatingIsoMaximalTorus F K H hd.reductiveH dH TH iH gH eH heH
  obtain ⟨y, hy⟩ := conjugate_image D q a₀ dsc dG dH ℓ pair art jH s₀ sH hd hr hc hiH hf hδ rfl
  have h₀ : coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ h)⁻¹ =
      GaloisPoint.extend F K G c.imageInG := hh.trans (extend_imageInG a₀ c).symm
  apply eq_of_conj hz hγ hγ' hg (ψ.symm (x⁻¹ * y * coverPoints F K a₀ h))
  apply ψ.injective
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  calc _ = x⁻¹ * (y * (coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) *
          (coverPoints F K a₀ h)⁻¹) * y⁻¹) * x := by group
    _ = _ := by rw [h₀, hy, ← hx]; group

end Langlands.Endoscopy.TransferFactor.Arch.Weil.ZTransferData

end

section

open Langlands.Endoscopy.TransferFactor.Weil (ZTransferData)
open Langlands.Endoscopy.TransferFactor.Weil.ZTransferData (regular_lift)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

namespace ZTransferData

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L L₁ : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {D₁ : StandardEndoscopicDatum L₁}
  {q : W →* (K ≃ₐ[F] K)}
  {G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
  {a₁ : AlgebraicFundamentalGroup.Choice F G₁} [IsAffineHom a₁.cover.X.hom]
  [LocallyOfFiniteType a₁.cover.X.hom]
  {z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁} {v : AbsoluteValue F ℝ}
  {h h' : affinePoints H₁ (CommAlgCat.of F F)} {g g' : affinePoints G' (CommAlgCat.of F F)}
  {x x' : affinePoints G₁' (CommAlgCat.of F F)} {r : ℂ}

/-- Every value at a matched pair is realized using the prescribed matching
lifts and a common cochain for the lifted inner twist. -/
theorem at_lifts (hr : z.IsArchRelativeFactorValue v h g h' g' r)
    (hx : z.IsImageLift h g x) (hx' : z.IsImageLift h' g' x') :
    IsInnerFormRelativeFactorValue D₁ q a₁ z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁
      z.sG₁ z.sH₁ v z.ψ₁ z.inner₁.choose h x h' x' r := by
  obtain ⟨_, _, hg, hg', y', hy', hval⟩ := hr
  obtain ⟨y, hy, u, hu⟩ := hval.resolve_right (fun hzero => hzero.1 ⟨x, hx⟩)
  obtain ⟨c, b, U, l, m, hc, he⟩ := hu
  obtain ⟨_, _, ⟨_, _, ⟨k, k', _, _, hk, hk', _⟩, _⟩, _, _⟩ :=
    hc.deltaIIIOne.choose_spec
  have hyx := unique_lift z.extG' hg z.transfer hc.choice k hk hy.1 hx.1 hx.2
  have hyx' := unique_lift z.extG' hg' z.transfer hc.choice' k' hk' hy'.1 hx'.1 hx'.2
  subst y y'
  exact change_cochain (u := u) v z.transfer (regular_lift z.extG' hx.1 hg).1
    (regular_lift z.extG' hx'.1 hg').1 z.inner₁.choose_spec ⟨c, b, U, l, m, hc, he⟩

omit [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    [IsSepClosure F K] [IsAffineHom G₁'.X.hom] in
/-- Without a matching lift of the first pair the relative value is zero,
regardless of the matching lift of the reference pair. -/
theorem zero_of_no_match (hr : z.IsArchRelativeFactorValue v h g h' g' r)
    (hm : ¬z.Matches h g) : r = 0 := by
  obtain ⟨_, _, _, _, _, _, hv⟩ := hr
  exact (hv.resolve_left (fun ⟨x, hx, _⟩ => hm ⟨x, hx⟩)).2

end ZTransferData

open Langlands.Endoscopy.TransferFactor.Arch.Weil.ZTransferData

/-- Single-valuedness and the relative cocycle identity of LS §§3.7, 4.1, 4.4. -/
theorem zRelativeFactor : ZRelativeFactorStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L L₁ D D₁ q G G' H G₁ G₁' H₁
    _ _ _ _ _ _ _ _ _ _ a₁ _ _ z v
  constructor
  · intro h h' g g' r s hr hs
    by_cases hm : z.Matches h g
    · obtain ⟨x, hx⟩ := hm
      obtain ⟨hg, hg', x', hx', -⟩ := hr.2.2
      exact innerFormRelativeFactorIndependence F K W L₁.untwisted 1 D₁ q G₁ G₁' H₁ a₁
        z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁ z.sG₁ z.sH₁ v z.ψ₁ z.inner₁.choose
        z.inner₁.choose z.transfer z.geometric₁ h h' x x' r s
        (regular_lift z.extG' hx.1 hg).1 (regular_lift z.extG' hx'.1 hg').1
        (at_lifts hr hx hx') (at_lifts hs hx hx')
    exact (zero_of_no_match hr hm).trans (zero_of_no_match hs hm).symm
  · intro h₁ h₂ h₃ g₁ g₂ g₃ r₁₂ r₂₃ r₁₃ hr₁₂ hr₂₃ hr₁₃
    by_cases hm : z.Matches h₁ g₁
    · obtain ⟨x₁, hx₁⟩ := hm
      -- Each reference pair supplies the matching lift for its index.
      obtain ⟨hg₁, hg₂, x₂, hx₂, -⟩ := hr₁₂.2.2
      obtain ⟨-, hg₃, x₃, hx₃, -⟩ := hr₂₃.2.2
      exact innerFormRelativeFactorTransitivity F K W L₁.untwisted 1 D₁ q G₁ G₁' H₁ a₁
        z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁ z.sG₁ z.sH₁ v z.ψ₁ z.inner₁.choose
        z.transfer z.geometric₁ h₁ h₂ h₃ x₁ x₂ x₃ r₁₂ r₂₃ r₁₃
        (regular_lift z.extG' hx₁.1 hg₁).1 (regular_lift z.extG' hx₂.1 hg₂).1
        (regular_lift z.extG' hx₃.1 hg₃).1
        (at_lifts hr₁₂ hx₁ hx₂) (at_lifts hr₂₃ hx₂ hx₃) (at_lifts hr₁₃ hx₁ hx₃)
    rw [zero_of_no_match hr₁₂ hm, zero_of_no_match hr₁₃ hm, zero_mul]

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
