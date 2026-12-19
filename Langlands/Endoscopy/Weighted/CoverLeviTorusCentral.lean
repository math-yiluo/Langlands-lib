import Langlands.Endoscopy.Weighted.CoverArrangementInputs
import Langlands.Endoscopy.Weighted.CoverLeviTorusLattice
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralizer
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Rational.ParabolicSplitComponentCocharacter
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacters
import Langlands.GroupScheme.AlgebraicFundamentalGroupPreimageCentralizerProof

/-!
# The preimage `R_sc` of a Levi subgroup is a split-torus centralizer in the cover
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.CoverPreimage Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E} {FLv : FaceLevi Rr V Q}

namespace CoverLevi

theorem mono_d (CL : CoverLevi FLv) : Mono CL.d.hom.hom :=
  have : IsClosedImmersion CL.d.hom.hom.left := CL.isCover.isDerivedSubgroup.1
  Over.mono_of_mono_left _

set_option backward.isDefEq.respectTransparency false in
/-- A central torus `Z` of `D` such that `Z × D_der → D` is a central fppf cover. -/
theorem exists_centralFppfCover (CL : CoverLevi FLv) :
    ∃ (Z : CommGroupScheme (Spec (CommRingCat.of F))) (iZ : Z.toGrp ⟶ P.D)
      (hic : IsCentral iZ), IsCentralFppfCover (centralProduct iZ CL.d hic) := by
  have hG : IsConnectedReductive P.D := CL.isCover.isConnectedReductive
  have : IsAffineHom P.D.X.hom := hG.isAffineHom
  have : Smooth P.D.X.hom := hG.smooth
  have hd := CL.isCover.isDerivedSubgroup
  obtain ⟨Z, D₀, iZ, d₀, -, -, hZ, hiZ, hic, hd₀, hepi⟩ :=
    reductiveCentralDerivedProduct F P.D hG
  let e := hd₀.isRepresentedBy.isoOfIsRepresentedBy hd.isRepresentedBy
  have he : e.hom ≫ CL.d = d₀ :=
    hd₀.isRepresentedBy.isoOfIsRepresentedBy_hom_comp _
  have heq : subgroupProductMap iZ d₀ =
      (Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap iZ CL.d := by
    simp only [subgroupProductMap, MonObj.comp_mul, ← Category.assoc, whiskerLeft_fst,
      whiskerLeft_snd]
    rw [Category.assoc (snd Z.X D₀.X), ← Grp.comp_hom_hom, he]
  have : Epi (subgroupProductMap iZ CL.d) := by
    have : Epi ((Z.X ◁ e.hom.hom.hom) ≫ subgroupProductMap iZ CL.d) := heq ▸ hepi
    exact epi_of_epi (Z.X ◁ e.hom.hom.hom) _
  exact ⟨Z, iZ, hic, isCentralFppfCover_centralProduct hG hd hZ hic hiZ⟩

/-- The composite `R_sc → L_sc → D_sc → D_der → D` is `R_sc → R → D`. -/
theorem comp_eq (CL : CoverLevi FLv) :
    CL.rIncl ≫ CL.incl ≫ CL.π ≫ CL.d = CL.πR ≫ L.l ≫ L.p := by
  rw [CL.comm, ← Category.assoc, CL.commR, Category.assoc, FLv.inLevi]

/-- The preimage `R_sc` of the Levi subgroup `R` in the simply connected cover is the
centralizer of a cocharacter of the cover. -/
theorem exists_cocharacter_torusCentralizer (CL : CoverLevi FLv) :
    ∃ Ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ CL.cover,
      (torusCentralizer Ψ).IsRepresentedBy (CL.rIncl ≫ CL.incl) := by
  have hG : IsConnectedReductive P.D := CL.isCover.isConnectedReductive
  have : IsAffineHom P.D.X.hom := hG.isAffineHom
  have : Smooth P.D.X.hom := hG.smooth
  have hπ := CL.isCover.isSimplyConnectedCover.isCentralIsogeny
  have := CL.mono_d
  obtain ⟨Z, iZ, hic, hm⟩ := CL.exists_centralFppfCover
  let a : V.torus.toGrp ⟶ P.D := CommGroupScheme.groupHom V.f ≫ i₀
  let χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ P.D :=
    CommGroupScheme.groupHom (centralizingCocharacter V.split a) ≫ a
  have hχ : torusCentralizer χ = torusCentralizer a := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact centralizingCocharacter_spec V.split a
  obtain ⟨Ψ, hΨ⟩ := exists_cover_cocharacter CL.d CL.π hπ hic hm χ
  have hT : IsTorus (Gm (Spec (CommRingCat.of F))).toGrp := isSplitTorus_gm.isTorus
  refine ⟨Ψ, ?_⟩
  have h1 : torusCentralizer Ψ =
      (SubgroupFunctor.range (L.l ≫ L.p)).comap (CL.π ≫ CL.d) := by
    rw [← hπ.torusCentralizer_comap hT Ψ,
      ← torusCentralizer_comp_comap_of_mono (Ψ ≫ CL.π) CL.d,
      ← SubgroupFunctor.comap_comp, Category.assoc, hΨ, hχ, V.centralizer.2]
  rw [h1]
  exact CL.preimageR

/-- `R_sc` is connected reductive and closed in the cover, and a split component `k` of `R_sc`
(its maximal central split torus) has centralizer `R_sc` in `L_sc`. -/
theorem exists_splitComponent_torusCentralizer (CL : CoverLevi FLv) :
    IsConnectedReductive CL.small ∧ IsClosedSubgroup (CL.rIncl ≫ CL.incl) ∧
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (k : A.toGrp ⟶ CL.small),
      IsSplitComponent k ∧ (torusCentralizer (k ≫ CL.rIncl)).IsRepresentedBy CL.rIncl := by
  obtain ⟨Ψ, hΨ⟩ := CL.exists_cocharacter_torusCentralizer
  have hC : IsConnectedReductive CL.cover :=
    CL.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom CL.cover.X.hom := hC.isAffineHom
  have : IsAffine CL.cover.X.left := isAffine_of_isAffineHom CL.cover.X.hom
  have hΨd : (Dynamic.centralizer Ψ).IsRepresentedBy (CL.rIncl ≫ CL.incl) := by
    rwa [← torusCentralizer_gm_eq_dynamicCentralizer]
  have hcl : IsClosedSubgroup (CL.rIncl ≫ CL.incl) :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer Ψ hΨd
  have hR : IsConnectedReductive CL.small :=
    dynamicCentralizerReductive F CL.cover hC Ψ CL.small _ hcl hΨd
  obtain ⟨⟨A, k, hk⟩, -⟩ := splitComponentStatement F CL.small hR
  refine ⟨hR, hcl, A, k, hk, ?_⟩
  obtain ⟨ν, hν⟩ := IsSplitComponent.exists_cocharacter_factor_of_dynamicCentralizer hk Ψ hΨd
  have : Mono CL.incl.hom.hom := CL.preimage.1
  have heq : torusCentralizer (k ≫ CL.rIncl ≫ CL.incl) =
      SubgroupFunctor.range (CL.rIncl ≫ CL.incl) := by
    apply le_antisymm
    · calc torusCentralizer (k ≫ CL.rIncl ≫ CL.incl)
          ≤ Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ k ≫ CL.rIncl ≫ CL.incl) :=
            torusCentralizer_le_dynamicCentralizer _ _
        _ = SubgroupFunctor.range (CL.rIncl ≫ CL.incl) := by rw [hν, hΨd.2]
    · rintro U g ⟨x, rfl⟩ V a t
      change U ⟶ CL.small.X at x
      have hc : Commute (a ≫ x) (t ≫ k.hom.hom) :=
        (commute_of_mem_center (hk.1.2 V t) (a ≫ x)).symm
      change (a ≫ x ≫ (CL.rIncl ≫ CL.incl).hom.hom) * (t ≫ (k ≫ CL.rIncl ≫ CL.incl).hom.hom) =
        (t ≫ (k ≫ CL.rIncl ≫ CL.incl).hom.hom) * (a ≫ x ≫ (CL.rIncl ≫ CL.incl).hom.hom)
      rw [Grp.comp_hom_hom k, ← Category.assoc a, ← Category.assoc t, ← MonObj.mul_comp,
        ← MonObj.mul_comp, hc.eq]
  have h1 : torusCentralizer (k ≫ CL.rIncl) =
      (torusCentralizer (k ≫ CL.rIncl ≫ CL.incl)).comap CL.incl := by
    rw [← Category.assoc, torusCentralizer_comp_comap_of_mono]
  rw [h1]
  exact SubgroupFunctor.IsRepresentedBy.comap_of_comp (E := SubgroupFunctor.range CL.incl)
    ⟨this, rfl⟩ ⟨hΨ.1, heq.symm⟩ CL.rIncl rfl

set_option backward.isDefEq.respectTransparency false in
/-- The image in `R` of a central homomorphism into `R_sc` is central: `R` is generated, fppf
locally, by a central torus of `D` and the image of `R_sc`. -/
theorem isCentral_comp_πR (CL : CoverLevi FLv)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (k : A.toGrp ⟶ CL.small)
    (hk : IsCentral k) : IsCentral (k ≫ CL.πR) := by
  have hπ := CL.isCover.isSimplyConnectedCover.isCentralIsogeny
  have := CL.mono_d
  obtain ⟨Z, iZ, hic, hm⟩ := CL.exists_centralFppfCover
  have hπf : IsCentralFppfCover CL.π := isCentralFppfCover_of_isCentralIsogeny hπ
  have : Mono (L.l ≫ L.p).hom.hom := V.centralizer.1
  have hZle : SubgroupFunctor.range iZ ≤
      torusCentralizer (CommGroupScheme.groupHom V.f ≫ i₀) := by
    rintro U g ⟨z, rfl⟩ V' a t
    change U ⟶ Z.X at z
    exact commute_of_mem_center (hic V' (a ≫ z)) _
  let f := V.centralizer.liftOfLE iZ hZle
  have hf : f ≫ (L.l ≫ L.p) = iZ := V.centralizer.liftOfLE_comp iZ hZle
  have hicR := isCentral_of_comp_mono hic (L.l ≫ L.p) f hf
  have hR := isCentralFppfCover_restrictedProduct iZ CL.d hic hm (L.l ≫ L.p) f hf
  have : QuasiCompact (restrictedProduct CL.d (L.l ≫ L.p) f hicR).hom.hom.left :=
    hR.quasiCompact
  have : Flat (restrictedProduct CL.d (L.l ≫ L.p) f hicR).hom.hom.left := hR.flat
  have : Surjective (restrictedProduct CL.d (L.l ≫ L.p) f hicR).hom.hom.left := hR.surjective
  have hD := isCentralFppfCover_toDerivedPart hπf CL.d (j := L.l ≫ L.p)
  have : QuasiCompact (toDerivedPart CL.π CL.d (L.l ≫ L.p)).hom.hom.left := hD.quasiCompact
  have : Flat (toDerivedPart CL.π CL.d (L.l ≫ L.p)).hom.hom.left := hD.flat
  have : Surjective (toDerivedPart CL.π CL.d (L.l ≫ L.p)).hom.hom.left := hD.surjective
  have hcond := congrArg (fun φ => φ.hom.hom)
    (subgroupIntersection_condition (CL.π ≫ CL.d) (L.l ≫ L.p))
  have hcomp := congrArg (fun φ => φ.hom.hom) CL.comp_eq
  simp only [Grp.comp_hom_hom] at hcond hcomp
  intro U x
  apply mem_center.mpr
  intro V' b r
  rw [← Category.comp_id r]
  refine AlgebraicFundamentalGroup.commute_of_fpqc
    (restrictedProduct CL.d (L.l ≫ L.p) f hicR).hom.hom (𝟙 L.R.X) (x ≫ (k ≫ CL.πR).hom.hom)
    (fun V'' b' r' => ?_) b r
  rw [Category.comp_id, restrictedProduct, comp_centralProduct]
  refine Commute.mul_right ?_ ?_
  · exact (commute_of_mem_center (hicR V'' (r' ≫ fst _ _)) _).symm
  rw [← Category.assoc r']
  refine AlgebraicFundamentalGroup.commute_of_fpqc
    (toDerivedPart CL.π CL.d (L.l ≫ L.p)).hom.hom
    (subgroupIntersectionSnd CL.d (L.l ≫ L.p)).hom.hom (x ≫ (k ≫ CL.πR).hom.hom)
    (fun V3 b3 r3 => ?_) b' (r' ≫ snd _ _)
  have hsnd : r3 ≫ (toDerivedPart CL.π CL.d (L.l ≫ L.p)).hom.hom ≫
      (subgroupIntersectionSnd CL.d (L.l ≫ L.p)).hom.hom =
      r3 ≫ (subgroupIntersectionSnd (CL.π ≫ CL.d) (L.l ≫ L.p)).hom.hom := by
    rw [← Grp.comp_hom_hom, toDerivedPart_snd]
  rw [hsnd]
  have hc : r3 ≫ (subgroupIntersectionFst (CL.π ≫ CL.d) (L.l ≫ L.p)).hom.hom ∈
      (SubgroupFunctor.range (CL.rIncl ≫ CL.incl)).carrier V3 := by
    rw [CL.preimageR.2, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    refine ⟨r3 ≫ (subgroupIntersectionSnd (CL.π ≫ CL.d) (L.l ≫ L.p)).hom.hom, ?_⟩
    simp only [Grp.comp_hom_hom, Category.assoc]
    rw [hcond]
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.1 hc
  have hs : r3 ≫ (subgroupIntersectionSnd (CL.π ≫ CL.d) (L.l ≫ L.p)).hom.hom =
      c ≫ CL.πR.hom.hom := by
    apply (cancel_mono (L.l ≫ L.p).hom.hom).mp
    simp only [Grp.comp_hom_hom, Category.assoc] at hc ⊢
    rw [← hcond, ← Category.assoc r3, ← hc]
    simp only [Category.assoc]
    rw [hcomp]
  rw [hs]
  have hkc : Commute ((b3 ≫ x) ≫ k.hom.hom) c := commute_of_mem_center (hk V3 (b3 ≫ x)) c
  change (b3 ≫ x ≫ (k ≫ CL.πR).hom.hom) * (c ≫ CL.πR.hom.hom) =
    (c ≫ CL.πR.hom.hom) * (b3 ≫ x ≫ (k ≫ CL.πR).hom.hom)
  have hkc' : (b3 ≫ x ≫ k.hom.hom) * c = c * (b3 ≫ x ≫ k.hom.hom) := by
    simpa only [Category.assoc] using hkc.eq
  rw [Grp.comp_hom_hom, ← Category.assoc x, ← Category.assoc b3, ← MonObj.mul_comp,
    ← MonObj.mul_comp, hkc']

end CoverLevi

end Langlands.Endoscopy.Weighted
