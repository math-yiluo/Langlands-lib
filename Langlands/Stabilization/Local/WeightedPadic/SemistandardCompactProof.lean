import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompact
import Langlands.Geometry.Building.KPMoyPrasadLieAdjointCompatibleProof
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.BruhatTits.SpecialCompact.ValidTorusRebasingProof
import Langlands.BruhatTits.SpecialCompact.AvailableSpecialVertexProof
import Langlands.BruhatTits.SpecialCompact.AvailableSpecialLeviCompactProof
import Langlands.BruhatTits.SpecialCompact.AvailableBasisProof
import Langlands.BruhatTits.SpecialCompact.AvailableCompactCore
import Langlands.BruhatTits.SpecialCompact.ApartmentCompactTransport
import Langlands.BruhatTits.SpecialCompact.SemistandardParabolicSplitting
import Langlands.BruhatTits.Iwasawa.AvailableProof
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Lie.WeightImagePullback
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.GroupScheme.Rational.ParabolicRootPresentationExistenceReduction
import Langlands.GroupScheme.Rational.RelativeRootNegationProof

/-! # A single special compact for the semistandard charts -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise ValuativeRel NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme BruhatTits BruhatTits.SpecialCompact Geometry.Building
open ParahoricBuildingData.LieFiltrationData

universe u
variable {F : Type u} [Field F] [ValuativeRel F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

section Building
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1200000 in
private theorem apartmentLattice (P : ParahoricBuildingData G) (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) : HasChamberLieLattice P.i (P.apartment.specialCompactSubgroup x) := by
  let L := P.lieFiltrationData centralizerModel affineRootGroupModel minimalCongruentOrder hP
  refine ⟨L.lieFiltration x 0, ?_, ?_, ?_⟩
  · have h := minimalCongruentCentralizerOrder F G P
    have hs := moyPrasadLieSpan F G P moyPrasadModel centralizerModel affineRootGroupModel
      minimalCongruentOrder hP h x 0
    have hl := P.moyPrasadLie_isLattice moyPrasadModel hP h x 0
    rw [hs] at hl
    exact hl
  · intro k hk
    have hx : k • P.apartmentMap x = P.apartmentMap x :=
      (P.apartment.mem_specialCompactSubgroup.mp hk).2
    have had : L.IsAdjointCompatible := lieFiltrationData_isAdjointCompatible P hP
    have hs := lieFiltrationOnBuilding_smul_apartmentMap had k x ((0 : ℝ≥0) : ℝ)
    rw [hx, lieFiltrationOnBuilding_apartmentMap, lieFiltrationReal_coe] at hs
    exact hs.symm
  intro ξ X hX
  let E := GenericLie.equiv 𝒪[F] G
  let Pos := ⨆ χ, ⨆ (_ : 0 < latticePairing P.S χ ξ), weightSpace P.i χ
  let Neg := ⨆ χ, ⨆ (_ : latticePairing P.S χ ξ ≤ 0), weightSpace P.i χ
  let PosO := (Pos.comap E.toLinearMap).restrictScalars 𝒪[F]
  let NegO := (Neg.comap E.toLinearMap).restrictScalars 𝒪[F]
  have hz : L.centralizerLieImage 0 ≤ NegO := by
    rintro _ ⟨Z, _, rfl⟩
    change E (GenericLie.map 𝒪[F] P.centralizer.j Z) ∈ Neg
    rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply]
    apply (show weightSpace P.i 0 ≤ Neg from le_iSup₂_of_le 0 (by simp) le_rfl)
    apply Lie.mem_weightSpace_zero_of_mem_torusCentralizer
    rw [← P.centralizer.isRepresentedBy.2]
    exact SubgroupFunctor.mem_range.2 ⟨(GenericLie.equiv 𝒪[F] P.centralizer.Z Z).toMul.val, rfl⟩
  let M := L.lieFiltration x 0
  have hsplit : L.lieFiltration x 0 ≤ (M ⊓ PosO) ⊔ (M ⊓ NegO) := by
    rw [lieFiltration_eq_sup_rootLie]
    refine sup_le (le_sup_of_le_right (le_inf (L.centralizerLieImage_le_lieFiltration x 0) hz))
      (iSup_le fun α => ?_)
    rcases lt_or_ge 0 (latticePairing P.S α ξ) with hα | hα
    · refine le_sup_of_le_left (le_inf (L.rootLie_le_lieFiltration x α 0)
        ((L.rootLie_le_rootLieSpace x α 0).trans ?_))
      intro Z hZ
      change E Z ∈ Pos
      refine (show RelativeRoot.positiveWeightSpan P.i α ≤ Pos from ?_) hZ
      refine iSup_le fun n => le_iSup₂_of_le (n.1 • α.val) ?_ le_rfl
      rw [← Nat.cast_smul_eq_nsmul ℤ, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos (by exact_mod_cast n.2) hα
    · refine le_sup_of_le_right (le_inf (L.rootLie_le_lieFiltration x α 0)
        ((L.rootLie_le_rootLieSpace x α 0).trans ?_))
      intro Z hZ
      change E Z ∈ Neg
      refine (show RelativeRoot.positiveWeightSpan P.i α ≤ Neg from ?_) hZ
      refine iSup_le fun n => le_iSup₂_of_le (n.1 • α.val) ?_ le_rfl
      rw [← Nat.cast_smul_eq_nsmul ℤ, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hα
  obtain ⟨Y, hY, Z, hZ, he⟩ := Submodule.mem_sup.mp (hsplit hX)
  exact ⟨Y, hY.1, Z, hZ.1, he.symm, hY.2, hZ.2⟩

end Building

private theorem lieMap_weights (i : S.toGrp ⟶ G) (f : G ⟶ H) (p : characterLattice S → Prop)
    (Y : GenericLie 𝒪[F] G)
    (hY : GenericLie.equiv 𝒪[F] G Y ∈ (⨆ χ, ⨆ (_ : p χ), weightSpace i χ)) :
    GenericLie.equiv 𝒪[F] H (GenericLie.map 𝒪[F] f Y) ∈
      (⨆ χ, ⨆ (_ : p χ), weightSpace (i ≫ f) χ) := by
  rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply]
  let N := (⨆ χ, ⨆ (_ : p χ), weightSpace (i ≫ f) χ)
  have h : (⨆ χ, ⨆ (_ : p χ), weightSpace i χ) ≤ N.comap (Lie.targetMapLinear f F) := by
    refine iSup₂_le fun χ hχ Z hZ => ?_
    exact (show weightSpace (i ≫ f) χ ≤ N from le_iSup₂_of_le χ hχ le_rfl)
      (lieKernelHomLinear_mem_weightSpace f i χ hZ)
  exact h hY

private theorem map_lattice (f : G ≅ H) {L : Submodule 𝒪[F] (GenericLie 𝒪[F] G)}
    (hL : Submodule.IsLattice F L) : Submodule.IsLattice F (L.map (GenericLie.map 𝒪[F] f.hom)) := by
  refine ⟨hL.fg.map _, ?_⟩
  let d : GenericLie 𝒪[F] G →ₗ[F] GenericLie 𝒪[F] H :=
    ((GenericLie.equiv 𝒪[F] H).symm.toLinearMap.comp (Lie.targetMapLinear f.hom F)).comp
      (GenericLie.equiv 𝒪[F] G).toLinearMap
  change Submodule.span F (d '' (L : Set (GenericLie 𝒪[F] G))) = ⊤
  rw [← Submodule.map_span, hL.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
  intro Y
  refine ⟨GenericLie.map 𝒪[F] f.inv Y, ?_⟩
  change GenericLie.map 𝒪[F] f.hom (GenericLie.map 𝒪[F] f.inv Y) = Y
  rw [← GenericLie.map_comp, f.inv_hom_id, GenericLie.map_id]

private theorem adjoint_comp_lieMap (f : G ⟶ H) (k : rationalPoints G) :
    (GenericLie.adjoint 𝒪[F] (rationalPoints.map f k)).comp (GenericLie.map 𝒪[F] f) =
      (GenericLie.map 𝒪[F] f).comp (GenericLie.adjoint 𝒪[F] k) := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← GenericLie.map_innerIso,
    ← GenericLie.map_innerIso, ← GenericLie.map_comp, ← GenericLie.map_comp,
    GroupScheme.innerIso_hom_comp, rationalPoints.map_apply]

private theorem lattice_mapIso {i : S.toGrp ⟶ G} {K : Subgroup (rationalPoints G)}
    (hK : HasChamberLieLattice i K) (f : G ≅ H) :
    HasChamberLieLattice (i ≫ f.hom) (K.map (rationalPoints.map f.hom)) := by
  obtain ⟨L, hL, ha, hs⟩ := hK
  refine ⟨L.map (GenericLie.map 𝒪[F] f.hom), map_lattice f hL, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    rw [← Submodule.map_comp, adjoint_comp_lieMap, Submodule.map_comp, ha k hk]
  rintro ξ _ ⟨X, hX, rfl⟩
  obtain ⟨Y, hY, Z, hZ, rfl, hpos, hneg⟩ := hs ξ X hX
  exact ⟨_, ⟨Y, hY, rfl⟩, _, ⟨Z, hZ, rfl⟩, map_add _ Y Z,
    lieMap_weights i f.hom (fun χ => 0 < latticePairing S χ ξ) Y hpos,
    lieMap_weights i f.hom (fun χ => latticePairing S χ ξ ≤ 0) Z hneg⟩

omit [ValuativeRel F] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem point_comp {M : GroupScheme (Spec (CommRingCat.of F))}
    (j : M ⟶ G) (k : G ⟶ H) (p : rationalPoints M) :
    rationalPoints.map k (rationalPoints.map j p) = rationalPoints.map (j ≫ k) p := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

omit [ValuativeRel F] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem point_iso (f : G ≅ H) (p : rationalPoints H) :
    rationalPoints.map f.hom (rationalPoints.map f.inv p) = p := by
  rw [point_comp, f.inv_hom_id, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

omit [ValuativeRel F] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem products_mapIso {K : Subgroup (rationalPoints G)}
    (hK : Iwasawa.AlgebraicParabolicProducts K) (f : G ≅ H) :
    Iwasawa.AlgebraicParabolicProducts (K.map (rationalPoints.map f.hom)) := by
  intro P j hj
  obtain ⟨hl, hr⟩ := hK P (j ≫ f.inv) (hj.comp_iso f.symm)
  have hp (p : rationalPoints P) :
      rationalPoints.map f.hom (rationalPoints.map (j ≫ f.inv) p) = rationalPoints.map j p := by
    rw [← point_comp, point_iso]
  constructor
  · refine Set.eq_univ_of_forall (fun x => ?_) |>.symm
    have hx := Set.mem_univ (rationalPoints.map f.inv x)
    rw [hl] at hx
    obtain ⟨_, ⟨p, rfl⟩, k, hk, he⟩ := Set.mem_mul.mp hx
    refine Set.mem_mul.mpr ⟨_, ⟨p, rfl⟩, _, ⟨k, hk, rfl⟩, ?_⟩
    rw [← hp, ← map_mul, he, point_iso]
  · refine Set.eq_univ_of_forall (fun x => ?_) |>.symm
    have hx := Set.mem_univ (rationalPoints.map f.inv x)
    rw [hr] at hx
    obtain ⟨k, hk, _, ⟨p, rfl⟩, he⟩ := Set.mem_mul.mp hx
    refine Set.mem_mul.mpr ⟨_, ⟨k, hk, rfl⟩, _, ⟨p, rfl⟩, ?_⟩
    rw [← hp, ← map_mul, he, point_iso]

omit [ValuativeRel F] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem map_comap_iso {M : GroupScheme (Spec (CommRingCat.of F))}
    (K : Subgroup (rationalPoints G)) (j : M ⟶ G) (j' : H ⟶ G) (f : M ≅ H)
    (hf : f.hom ≫ j' = j) :
    (K.comap (rationalPoints.map j)).map (rationalPoints.map f.hom) =
      K.comap (rationalPoints.map j') := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Subgroup.mem_comap, point_comp, hf]
    exact hy
  · intro hx
    refine ⟨_, ?_, point_iso f x⟩
    change rationalPoints.map j (rationalPoints.map f.inv x) ∈ K
    rw [← hf, ← point_comp, point_iso]
    exact hx

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem availableData (hG : IsConnectedReductive G) (𝔅 : KPBuildingAssignment.{u})
    (hA : 𝔅.IsAvailableFor F G hG) (i : S.toGrp ⟶ G)
    (hS : (𝔅.datum F G hG).base.S = S) (hi : HEq (𝔅.datum F G hG).base.i i)
    (x : (𝔅.datum F G hG).base.Apartment)
    (hx : (𝔅.datum F G hG).base.apartment.IsSpecialApartmentVertex x) :
    let K := (𝔅.datum F G hG).base.apartment.specialCompactSubgroup x
    IsCompactOpenMaximal F K ∧ Iwasawa.AlgebraicParabolicProducts K ∧
      HasWeylRepresentatives i K ∧ HasChamberLieLattice i K := by
  subst S
  obtain rfl := eq_of_heq hi
  let D := 𝔅.datum F G hG
  obtain ⟨ν, hν, -⟩ := exists_generic_standardFace_realizing relativeRootNegation hG D.base.i
    D.base.isMaximalSplitTorus 0
  obtain ⟨-, hmax, hw⟩ := availableCompactCore D hA.groupAxioms ν hν x hx
  exact ⟨hmax, ((Iwasawa.availableIwasawa F G hG 𝔅 hA ν hν).1 x hx).2.2.1.1, hw,
    apartmentLattice D.base hA.groupAxioms.affineRootSystem.apartmentAxioms x⟩

omit [IsNonarchimedeanLocalField F] in
private theorem liftLevi {i : S.toGrp ⟶ G} {K : Subgroup (rationalPoints G)}
    (hK : SemistandardCompact i K) {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] (s : S.toGrp ⟶ M) (j : M ⟶ G) (hs : s ≫ j = i)
    (s' : S.toGrp ⟶ H) (j' : H ⟶ G) (hs' : s' ≫ j' = i)
    {C : SubgroupFunctor G} (hj : C.IsRepresentedBy j) (hj' : C.IsRepresentedBy j')
    (hd : let K₀ := K.comap (rationalPoints.map j)
          IsCompactOpenMaximal F K₀ ∧ Iwasawa.AlgebraicParabolicProducts K₀ ∧
            HasWeylRepresentatives s K₀ ∧ HasChamberLieLattice s K₀) :
    SemistandardCompact s' (K.comap (rationalPoints.map j')) := by
  let f := hj.isoOfIsRepresentedBy hj'
  have hf : f.hom ≫ j' = j := hj.isoOfIsRepresentedBy_hom_comp hj'
  have hsf : s ≫ f.hom = s' := hj'.hom_ext (by rw [Category.assoc, hf, hs, hs'])
  have hk := map_comap_iso K j j' f hf
  obtain ⟨hmax, hprod, hw, hlat⟩ := hd
  refine ⟨hk ▸ isCompactOpenMaximal_mapIso f _ hmax, hk ▸ products_mapIso hprod f, ?_, ?_, ?_⟩
  · rw [← hk]
    apply HasWeylRepresentatives.map_basedIso (Iso.refl S) f _ hw
    change s ≫ f.hom = 𝟙 _ ≫ s'
    rw [Category.id_comp, hsf]
  · intro ξ m u hm hu
    have hm' := Dynamic.centralizer_le_comap (CommGroupScheme.groupHom ξ ≫ s') j' _ hm
    have hu' := Dynamic.unipotent_le_comap (CommGroupScheme.groupHom ξ ≫ s') j' _ hu
    rw [Category.assoc, hs'] at hm' hu'
    rw [Subgroup.mem_comap, map_mul, Subgroup.mem_comap, Subgroup.mem_comap]
    exact hK.split ξ hm' hu'
  · rw [← hk, ← hsf]
    exact lattice_mapIso hlat f

set_option maxHeartbeats 1400000 in
/-- All chambers use the compact at one special vertex. Each cocharacter
centralizer inherits its preimage by passing to a standard face. -/
theorem semistandardCompact : SemistandardCompactStatement.{u} := by
  intro F _ _ _ _ G _ hG S i hi
  obtain ⟨𝔅₀, h𝔅₀⟩ := bruhatTitsAvailability.{u}
  obtain ⟨𝔅, h𝔅, hS, hi'⟩ := validAssignmentTorusRebasing 𝔅₀ h𝔅₀ F G hG S i hi
  subst S
  obtain rfl := eq_of_heq hi'
  let D := (𝔅.datum F G hG).base
  have hA : 𝔅.IsAvailableFor F G hG := h𝔅.isAvailableFor
  obtain ⟨x, hx⟩ := availableSpecialVertexExistence F G hG 𝔅 hA
  let K := D.apartment.specialCompactSubgroup x
  have hK : SemistandardCompact D.i K := by
    obtain ⟨ν, hν, -⟩ := exists_generic_standardFace_realizing relativeRootNegation hG D.i hi 0
    have hp := (availableSimultaneousStandardBasis F G hG 𝔅 h𝔅 ν hν x hx).1
    exact ⟨hp.2.1, ((Iwasawa.availableIwasawa F G hG 𝔅 hA ν hν).1 x hx).2.2.1.1, hp.2.2.1,
      fun ξ => mul_mem_iff_of_weylRepresentatives hG hi hν hp.2.2.1 hp.2.2.2 ξ,
      apartmentLattice D hA.groupAxioms.affineRootSystem.apartmentAxioms x⟩
  refine ⟨K, hK, ?_⟩
  intro ξ M _ j s hj hs
  obtain ⟨ν, hν, -, -, -, hL⟩ := exists_generic_standardFace_realizing relativeRootNegation hG D.i hi ξ
  let J := simpleRootFace D.i ν ξ
  let : IsAffineHom (Standard.leviScheme D.i ν J).X.hom :=
    (Standard.isClosedSubgroup_leviHom D.i ν J).isAffineHom
  obtain ⟨hM, 𝔅M, hAM, hSM, hiM, xM, hxM, hKM⟩ :=
    availableSpecialLeviCompact F G hG 𝔅 h𝔅 ν hν x hx J (simpleRootFace_subset D.i ν ξ)
  have hj₀ := Standard.isRepresentedBy_leviHom D.i ν J
  rw [hL] at hj₀
  apply liftLevi hK (Standard.leviTorusHom D.i ν J) (Standard.leviHom D.i ν J)
    (Standard.leviTorusHom_comp D.i ν J) s j hs hj₀ hj
  have hd := availableData hM 𝔅M hAM (Standard.leviTorusHom D.i ν J) hSM hiM xM hxM
  rw [hKM] at hd
  exact hd

end Langlands.Stabilization.Local.WeightedPadic
