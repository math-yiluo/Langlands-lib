import Langlands.Geometry.Building.UnramifiedDepth.TorusCoefficients
import Langlands.Geometry.Building.UnramifiedDepth.IntegralModelCoefficients
import Langlands.Geometry.Building.TorusFiltration.FunctorialityProof

/-! # Transport of the minimal congruent torus filtration -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Oₗ" => fixedFieldIntegers l
local notation "Oꜰ" => fixedFieldIntegers F
local notation "Ωₗ" => SeparableClosure l
local notation "Ωꜰ" => SeparableClosure F

/-- A valuation-preserving coefficient square transports the subgroup at
every minimal congruent depth. -/
theorem map_minimalCongruentPoints_le_of_fieldIso_square
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (T : CommGroupScheme (Spec (CommRingCat.of Kₗ))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)
    (hT' : IsTorus ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T).toGrp) (r : ℝ≥0) :
    (minimalCongruentPoints l T hT r).map (baseChangeSectionHom (fieldIsoSpecMap e) T.toGrp) ≤
      minimalCongruentPoints F ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T) hT' r := by
  let eO := fixedFieldIntegersEquivOfFieldIsoSquare e f he hval
  let kAlg : Algebra Kₗ Kꜰ := e.toRingHom.toAlgebra
  let oAlg : Algebra Oₗ Oꜰ := eO.toRingHom.toAlgebra
  let okAlg : Algebra Oₗ Kꜰ := (e.toRingHom.comp (algebraMap Oₗ Kₗ)).toAlgebra
  let : SMul Kₗ Kꜰ := kAlg.toSMul
  let : SMul Oₗ Oꜰ := oAlg.toSMul
  let : SMul Oₗ Kꜰ := okAlg.toSMul
  let : IsScalarTower Oₗ Kₗ Kꜰ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower Oₗ Oꜰ Kꜰ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ => rfl)
  let : IsLocalHom (algebraMap Oₗ Oꜰ) := IsLocalHom.of_surjective _ eO.surjective
  let U := (CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T
  let b := baseChangeSectionHom (fieldIsoSpecMap e) T.toGrp
  have hCongruence
      (M : IntegralModel Oₗ Kₗ T.toGrp) (N : IntegralModel Oꜰ Kꜰ U.toGrp)
      (hM : M.IsSmooth) (hMN : M.integralPoints.map b ≤ N.integralPoints) (n : ℕ+) :
      (M.congruenceSubgroupAt n).map b ≤ N.congruenceSubgroupAt n := by
    have hid : (rationalPoints.map (𝟙 U.toGrp)).comp (rationalExtend Kₗ Kꜰ T.toGrp) = b := by
      rw [rationalExtend_hom_eq_baseChangeSectionHom]
      change (rationalPoints.map (𝟙 U.toGrp)).comp b = b
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    have hext := IntegralModel.fixedField_hasSmoothHomExtension
      IntegralModel.smoothHomExtension F
    have h := M.map_congruenceSubgroupAt_le_of_coefficientIso N (𝟙 U.toGrp)
      eO.bijective hext hM (by rw [hid]; exact hMN) n
    rwa [hid] at h
  have hZero : (connectedNeronModel l T hT).integralPoints.map b ≤
      (connectedNeronModel F U hT').integralPoints := by
    rw [connectedNeronModel_integralPoints, connectedNeronModel_integralPoints]
    exact map_localTorusFiltration_zero_le_of_fieldIso_square e f he hval T hT hT'
  have hFirst : (connectedNeronModel l T hT).congruenceSubgroup.map b ≤
      (connectedNeronModel F U hT').congruenceSubgroup := by
    simpa only [IntegralModel.congruenceSubgroupAt_one] using
      hCongruence _ _ (connectedNeronModel_isSmooth l T hT) hZero 1
  have hShallow (q : Set.Iio (1 : ℝ≥0)) :
      (minimalCongruentShallowSubgroup l T hT q).map b ≤
        minimalCongruentShallowSubgroup F U hT' q := by
    by_cases hq : (q : ℝ≥0) = 0
    · simpa only [minimalCongruentShallowSubgroup, ite_eq_left hq] using hZero
    · rw [minimalCongruentShallowSubgroup, minimalCongruentShallowSubgroup,
        ite_eq_right hq, ite_eq_right hq, Subgroup.map_sup]
      exact sup_le_sup hFirst (map_inducedTorusStandardImages_le_of_fieldIso_square e f he hval T q)
  have hPositive (q : Set.Iio (1 : ℝ≥0)) (n : ℕ+) :
      (minimalCongruentShallowCongruence l T hT q n).map b ≤
        minimalCongruentShallowCongruence F U hT' q n := by
    let M := minimalCongruentModel l T hT q
    let N := minimalCongruentModel F U hT' q
    have hM := M.property.2.2.trans (minimalCongruentPoints_of_lt_one l T hT q)
    have hN := N.property.2.2.trans (minimalCongruentPoints_of_lt_one F U hT' q)
    rw [minimalCongruentShallowCongruence_eq l T hT q n M.val M.property.1 hM,
      minimalCongruentShallowCongruence_eq F U hT' q n N.val N.property.1 hN]
    exact hCongruence M.val N.val M.property.1 (by rw [hM, hN]; exact hShallow q) n
  change (minimalCongruentPoints l T hT r).map b ≤ minimalCongruentPoints F U hT' r
  unfold minimalCongruentPoints
  cases ⌊r⌋₊ with
  | zero => exact hShallow _
  | succ n => exact hPositive _ (Nat.succPNat n)

/-- Base change of a section along a map and its section recovers the original section. -/
theorem baseChangeSectionIso_on_sections
    {S S' : Scheme.{u}} (b : S' ⟶ S) (a : S ⟶ S') (ha : a ≫ b = 𝟙 S)
    (G : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ G.X) :
    baseChangeSectionHom a ((GroupScheme.baseChange b).obj G)
        (baseChangeSectionHom b G x) ≫ (baseChangeSectionIso b a ha G).hom.hom.hom = x := by
  have htransport (c : S ⟶ S) (hc : c = 𝟙 S) :
      (eqToIso (congrArg (fun d => (GroupScheme.baseChange d).obj G) hc)).hom.hom.hom.left ≫
        pullback.fst G.X.hom (𝟙 S) = pullback.fst G.X.hom c := by
    subst c
    simp
  have hproj : (baseChangeSectionIso b a ha G).hom.hom.hom.left =
      pullback.fst (pullback.snd G.X.hom b) a ≫ pullback.fst G.X.hom b := by
    simp only [baseChangeSectionIso, Iso.trans_hom, Iso.symm_hom, Grp.comp_hom_hom,
      Over.comp_left, baseChangeIdIso_hom_left, htransport _ ha,
      baseChangeCompIso_inv_fst]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, hproj]
  change (baseChangeSectionHom a ((GroupScheme.baseChange b).obj G)
    (baseChangeSectionHom b G x)).left ≫
      pullback.fst ((GroupScheme.baseChange b).obj G).X.hom a ≫ pullback.fst G.X.hom b = x.left
  rw [← Category.assoc, baseChangeSectionHom_fst, Category.assoc,
    baseChangeSectionHom_fst, ← Category.assoc, ha]
  exact Category.id_comp _

/-- The valuation-preserving coefficient change also reflects membership
in the minimal congruent depth subgroups. -/
theorem baseChangeSectionHom_mem_minimalCongruentPoints_iff_of_fieldIso_square
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (T : CommGroupScheme (Spec (CommRingCat.of Kₗ))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)
    (hT' : IsTorus ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T).toGrp)
    (r : ℝ≥0) (x : rationalPoints T.toGrp) :
    baseChangeSectionHom (fieldIsoSpecMap e) T.toGrp x ∈
        minimalCongruentPoints F ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T) hT' r ↔
      x ∈ minimalCongruentPoints l T hT r := by
  refine ⟨?_, fun hx => map_minimalCongruentPoints_le_of_fieldIso_square
    e f he hval T hT hT' r ⟨x, hx, rfl⟩⟩
  intro hx
  have he' : (algebraMap Kₗ Ωₗ).comp e.symm.toRingHom =
      f.symm.toRingHom.comp (algebraMap Kꜰ Ωꜰ) := by
    apply RingHom.ext
    intro z
    have h := DFunLike.congr_fun he (e.symm z)
    change (algebraMap Kꜰ Ωꜰ) (e (e.symm z)) = f ((algebraMap Kₗ Ωₗ) (e.symm z)) at h
    change (algebraMap Kₗ Ωₗ) (e.symm z) = f.symm ((algebraMap Kꜰ Ωꜰ) z)
    rw [e.apply_symm_apply] at h
    rw [h, f.symm_apply_apply]
  have hval' (z : Ωꜰ) : algebraicExtensionAddValuation l Ωₗ (f.symm z) =
      algebraicExtensionAddValuation F Ωꜰ z := by
    rw [← hval (f.symm z), f.apply_symm_apply]
  let b := fieldIsoSpecMap e
  let a := fieldIsoSpecMap e.symm
  have hab : a ≫ b = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact e.symm_apply_apply z
  let U := (CommGroupScheme.baseChange b).obj T
  let V := (CommGroupScheme.baseChange a).obj U
  let d : V.toGrp ≅ T.toGrp := baseChangeSectionIso b a hab T.toGrp
  have hV : IsTorus V.toGrp := IsTorus.of_iso d hT
  let y := baseChangeSectionHom b T.toGrp x
  let z := baseChangeSectionHom a U.toGrp y
  have hz : z ∈ minimalCongruentPoints l V hV r :=
    map_minimalCongruentPoints_le_of_fieldIso_square e.symm f.symm he' hval' U hT' hV r
      ⟨y, hx, rfl⟩
  have hfinal := minimalCongruentFunctoriality l V T hV hT (Additive.ofMul d.hom) r
    (show rationalPoints.map d.hom z ∈
      (minimalCongruentPoints l V hV r).map (rationalPoints.map d.hom) from ⟨z, hz, rfl⟩)
  change (z ≫ d.hom.hom.hom) ∈ minimalCongruentPoints l T hT r at hfinal
  have hback : z ≫ d.hom.hom.hom = x := baseChangeSectionIso_on_sections b a hab T.toGrp x
  rwa [hback] at hfinal

/-- The valuation-preserving coefficient change carries the depth subgroup
onto the target depth subgroup. -/
theorem map_minimalCongruentPoints_eq_of_fieldIso_square
    (e : Kₗ ≃+* Kꜰ) (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp e.toRingHom = f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (T : CommGroupScheme (Spec (CommRingCat.of Kₗ))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)
    (hT' : IsTorus ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T).toGrp)
    (r : ℝ≥0) :
    (minimalCongruentPoints l T hT r).map (baseChangeSectionHom (fieldIsoSpecMap e) T.toGrp) =
      minimalCongruentPoints F ((CommGroupScheme.baseChange (fieldIsoSpecMap e)).obj T) hT' r := by
  have : IsIso (fieldIsoSpecMap e) := isIso_SpecMap_iff.mpr e.bijective
  refine le_antisymm (map_minimalCongruentPoints_le_of_fieldIso_square e f he hval T hT hT' r) ?_
  intro y hy
  obtain ⟨x, rfl⟩ := (baseChangeSectionHom_bijective_of_isIso (fieldIsoSpecMap e) T.toGrp).surjective y
  exact ⟨x, (baseChangeSectionHom_mem_minimalCongruentPoints_iff_of_fieldIso_square
    e f he hval T hT hT' r x).mp hy, rfl⟩

end Langlands.Geometry.Building
