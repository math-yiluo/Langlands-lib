import Langlands.Geometry.Building.UnramifiedDepth.TorusDepth
import Langlands.Geometry.Building.UnramifiedDepth.SharpChart
import Langlands.Geometry.Building.KPLocalMoyPrasadProductWith
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorus
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # The upper Moy–Prasad groups under unramified coefficient comparison -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

section Centralizers

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of K))}
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ H}

private theorem exists_centralizerIso_of_basedExtension
    (B : CentralizerDatum i) (C : CentralizerDatum j)
    (g : baseChanged k K G ≅ H) (s : (CommGroupScheme.baseChange (baseMap k K)).obj S ≅ T)
    (hs : (GroupScheme.baseChange (baseMap k K)).map i ≫ g.hom =
      CommGroupScheme.groupHom s.hom ≫ j) :
    ∃ q : baseChanged k K B.Z ≅ C.Z,
      q.hom ≫ C.j = (GroupScheme.baseChange (baseMap k K)).map B.j ≫ g.hom := by
  have hr : (torusCentralizer j).IsRepresentedBy
      ((GroupScheme.baseChange (baseMap k K)).map B.j ≫ g.hom) :=
    (B.isRepresentedBy_baseChange (K := K)).torusCentralizer_of_iso_square
      (CommGroupScheme.groupIso s) g hs
  exact ⟨hr.isoOfIsRepresentedBy C.isRepresentedBy,
    hr.isoOfIsRepresentedBy_hom_comp C.isRepresentedBy⟩

end Centralizers

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Ωₗ" => SeparableClosure l
local notation "Ωꜰ" => SeparableClosure F
local notation "Oₗ" => fixedFieldIntegers l
local notation "Oꜰ" => fixedFieldIntegers F

variable [upperAlg : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField l)))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData l G) (C : BuildingData F H)

local notation "b" => baseMap (inertiaFixedField l) (inertiaFixedField F)
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) B.i

/-- In a based coefficient comparison, the map on centralizers carries the image
of the minimal congruent torus term onto the corresponding target image. -/
theorem map_minimalCongruentTorusImage_of_fieldIso_square
    (g : baseChanged Kₗ Kꜰ G ≅ H) (s : S_K ≅ C.S)
    (hs : i_K ≫ g.hom = CommGroupScheme.groupHom s.hom ≫ C.i)
    (hbij : Function.Bijective (algebraMap Kₗ Kꜰ))
    (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp (algebraMap Kₗ Kꜰ) =
      f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z) (r : ℝ≥0) :
    (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r).map
        ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) =
      C.torusImageWith (C.minimalCongruentTorusFiltration hU) r := by
  let T := B.centralizerTorus hT
  let U := C.centralizerTorus hU
  let T' := (CommGroupScheme.baseChange b).obj T
  have hT' : IsTorus T'.toGrp := hT.baseChange (K := Kꜰ)
  let : IsAffine T'.X.left := SplittingAssembly.isAffine_of_isTorus T'.toGrp hT'
  obtain ⟨q, hq⟩ := exists_centralizerIso_of_basedExtension B.centralizer C.centralizer g s hs
  let e := RingEquiv.ofBijective (algebraMap Kₗ Kꜰ) hbij
  have hTor : (minimalCongruentPoints l T hT r).map (rationalExtend Kₗ Kꜰ T.toGrp) =
      minimalCongruentPoints F T' hT' r := by
    rw [rationalExtend_hom_eq_baseChangeSectionHom]
    exact map_minimalCongruentPoints_eq_of_fieldIso_square e f he hval T hT hT' r
  have hTor' := minimalCongruentPoints_map_iso F T' U hT' hU q r
  rw [← hTor, Subgroup.map_map] at hTor'
  unfold torusImageWith minimalCongruentTorusFiltration
  rw [← hTor', Subgroup.map_map, Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  change rationalPoints.map g.hom
    (rationalExtend Kₗ Kꜰ G (rationalPoints.map B.centralizer.j x)) =
      rationalPoints.map C.centralizer.j
        (rationalPoints.map q.hom (rationalExtend Kₗ Kꜰ B.centralizer.Z x))
  rw [rationalExtend_map, ← rationalPoints.map_comp_apply, ← rationalPoints.map_comp_apply, hq]

/-- A based upper chart comparison carrying the root-generated groups onto one another
carries the full minimal congruent Moy–Prasad groups onto one another. -/
theorem map_minimalCongruentMoyPrasad_of_fieldIso_square
    (g : baseChanged Kₗ Kꜰ G ≅ H) (s : S_K ≅ C.S)
    (hs : i_K ≫ g.hom = CommGroupScheme.groupHom s.hom ≫ C.i)
    (hbij : Function.Bijective (algebraMap Kₗ Kꜰ))
    (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp (algebraMap Kₗ Kꜰ) =
      f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z)
    (x : B.Apartment) (y : C.Apartment) (r : ℝ≥0)
    (hroot : (B.apartment.sharpFiltration x (fun _ => (r : ℝ))).map
        ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) =
      C.apartment.sharpFiltration y (fun _ => (r : ℝ))) :
    (B.minimalCongruentMoyPrasad hT x r).map
        ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) =
      C.minimalCongruentMoyPrasad hU y r := by
  rw [minimalCongruentMoyPrasad, minimalCongruentMoyPrasad, moyPrasadWith_eq_sup,
    moyPrasadWith_eq_sup, Subgroup.map_sup,
    B.map_minimalCongruentTorusImage_of_fieldIso_square C g s hs hbij f he hval hT hU r, hroot]

/-- A chart isomorphism across the coefficient square can be chosen to identify
the whole depth filtration at corresponding apartment points. -/
theorem exists_chartIso_of_fieldIso_with_depth
    (g : baseChanged Kₗ Kꜰ G ≅ H)
    (hbij : Function.Bijective (algebraMap Kₗ Kꜰ))
    (horder : ∀ t : Kₗˣ, IntegerValuation.order (MaximalUnramified.valuation F)
      (Units.map (algebraMap Kₗ Kꜰ).toMonoidHom t) =
        IntegerValuation.order (MaximalUnramified.valuation l) t)
    (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp (algebraMap Kₗ Kꜰ) =
      f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z) :
    ∃ (c : rationalPoints H) (s : S_K ≅ C.S) (a : B.Apartment ≃ᵃ[ℝ] C.Apartment)
      (E : B.ReducedBuilding ≃ C.ReducedBuilding),
      i_K ≫ g.hom = CommGroupScheme.groupHom s.hom ≫ C.i ≫ (H.innerIso c).hom ∧
      B.apartment.IsChartIso C.apartment
        ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) c a E ∧
      ∀ (x : B.Apartment) (y : C.Apartment), E (B.apartmentMap x) = C.apartmentMap y →
        ∀ r : ℝ≥0, (B.minimalCongruentMoyPrasad hT x r).map
          ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) =
            C.minimalCongruentMoyPrasad hU y r := by
  have hmax : IsMaximalSplitTorus (T := S_K) i_K :=
    B.isMaximalSplitTorus.baseChange_fieldIso (RingEquiv.ofBijective (algebraMap Kₗ Kꜰ) hbij)
  obtain ⟨k, s', hk⟩ := (maximalSplitTorusConjugacy.{u} Kꜰ H C.isConnectedReductive).1
    S_K C.S (i_K ≫ g.hom) C.i (hmax.comp_iso g) C.isMaximalSplitTorus
  let s := CommGroupScheme.isoOfGroupIso s'
  let g' := g ≪≫ H.innerIso k
  have hs : i_K ≫ g'.hom = CommGroupScheme.groupHom s.hom ≫ C.i := by
    rw [Iso.trans_hom, ← Category.assoc]
    exact hk
  have hν : ∃ t : Kₗˣ, IntegerValuation.order (MaximalUnramified.valuation l) t ≠ 0 := by
    obtain ⟨t, ht⟩ := MaximalUnramified.exists_order_eq_one l
    exact ⟨t, ht.trans_ne one_ne_zero⟩
  obtain ⟨a, E, hE, hroot⟩ := B.exists_basedChartIso_of_fieldIso_with_sharpFiltration
    C g' s hs hbij horder hν hmax
  let E' := E.trans (MulAction.toPerm k⁻¹)
  refine ⟨k⁻¹, s, a, E', ?_, ?_, ?_⟩
  · have hComp : (H.innerIso k).hom ≫ (H.innerIso k⁻¹).hom = 𝟙 H := by
      rw [H.innerIso_inv_hom]
      exact (H.innerIso k).hom_inv_id
    rw [← Category.assoc, ← hs, Iso.trans_hom, Category.assoc, Category.assoc,
      hComp, Category.comp_id]
  · refine ⟨fun p x => ?_, hE.transportedRoots_eq⟩
    rw [Equiv.trans_apply, hE.map_smul_apartmentMap, MonoidHom.comp_apply, mul_one,
      MulAction.toPerm_apply, ← mul_smul]
    congr 1
    rw [Iso.trans_hom, rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← mul_assoc, inv_mul_cancel_left,
      MonoidHom.comp_apply]
  · intro x y hxy r
    have hx : E (B.apartmentMap x) = C.apartmentMap (a x) := by
      simpa only [one_smul, map_one, one_mul] using hE.map_smul_apartmentMap 1 x
    have hy : C.apartmentMap y = k⁻¹ • C.apartmentMap (a x) := by
      change k⁻¹ • E (B.apartmentMap x) = C.apartmentMap y at hxy
      exact hxy.symm.trans (congrArg (k⁻¹ • ·) hx)
    have hmap := B.map_minimalCongruentMoyPrasad_of_fieldIso_square
      C g' s hs hbij f he hval hT hU x (a x) r (hroot x r)
    rw [← C.minimalCongruentMoyPrasad_map_conj hU k⁻¹ (a x) y hy r, ← hmap, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro p
    change rationalPoints.map g.hom (rationalExtend Kₗ Kꜰ G p) =
      k⁻¹ * (rationalPoints.map g'.hom (rationalExtend Kₗ Kꜰ G p)) * (k⁻¹)⁻¹
    rw [Iso.trans_hom, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    simp [mul_assoc]

/-- Once the point groups agree, the upper Lie lattice comparison follows from
smooth extension and descent along the integer-ring isomorphism. -/
theorem map_baseChangeMap_mem_moyPrasadDepthLie_iff
    (g : baseChanged Kₗ Kꜰ G ≅ H)
    (hbij : Function.Bijective (algebraMap Kₗ Kꜰ))
    (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp (algebraMap Kₗ Kꜰ) =
      f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z)
    (x : B.Apartment) (y : C.Apartment) (r : ℝ≥0)
    (hgroups : (B.minimalCongruentMoyPrasad hT x r).map
          ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) =
        C.minimalCongruentMoyPrasad hU y r)
    (X : GenericLie Oₗ G) :
    GenericLie.map Oꜰ g.hom (GenericLie.baseChangeMap Oₗ Oꜰ Kꜰ G X) ∈
        C.moyPrasadDepthLie hU y r ↔ X ∈ B.moyPrasadDepthLie hT x r := by
  let e := RingEquiv.ofBijective (algebraMap Kₗ Kꜰ) hbij
  let eO := fixedFieldIntegersEquivOfFieldIsoSquare e f he hval
  let oAlg : Algebra Oₗ Oꜰ := eO.toRingHom.toAlgebra
  let okAlg : Algebra Oₗ Kꜰ := ((algebraMap Kₗ Kꜰ).comp (algebraMap Oₗ Kₗ)).toAlgebra
  let : SMul Kₗ Kꜰ := upperAlg.toSMul
  let : SMul Oₗ Oꜰ := oAlg.toSMul
  let : SMul Oₗ Kꜰ := okAlg.toSMul
  let : IsScalarTower Oₗ Kₗ Kꜰ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower Oₗ Oꜰ Kꜰ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ => rfl)
  let M := B.moyPrasadDepthModel hT x r
  let N := C.moyPrasadDepthModel hU y r
  have hpts : M.model.integralPoints.map
        ((rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ G)) =
      N.model.integralPoints := by
    rw [M.points_eq, N.points_eq]
    exact hgroups
  exact M.model.map_baseChangeMap_mem_lieLattice_iff_of_coefficientIso N.model g eO.bijective
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    M.smooth N.smooth hpts X

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
