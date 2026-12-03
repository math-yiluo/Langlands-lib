import Langlands.Geometry.Building.Admissible.SplitAdaptedFixedPoint
import Langlands.Geometry.Building.Admissible.SplitAdaptedRootScaling
import Langlands.Geometry.Building.Admissible.SplitAdaptedSpecialPoint
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.Geometry.Building.TorusRestrictedRootFixer
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell
import Langlands.GroupScheme.Rational.RootFactorizationFromExistence

/-! # Transport of depth-zero root filtrations at translates of a split special point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)

local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of k) 1

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem splitRootLinePoint_zero (z : Ga ⟶ G) : splitRootLinePoint z 0 = 1 := by
  rw [splitRootLinePoint, ofAdd_zero, map_one, MonObj.one_comp]

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem exists_coordinate_of_mem_range {z : Ga ⟶ G} {p : rationalPoints G}
    (hp : p ∈ (SubgroupFunctor.range z).carrier (Over.mk (𝟙 _))) :
    ∃ c : k, splitRootLinePoint z c = p := by
  obtain ⟨q, rfl⟩ := SubgroupFunctor.mem_range.mp hp
  obtain ⟨c, rfl⟩ := (gaRationalEquiv k).surjective q
  exact ⟨c.toAdd, rfl⟩

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem splitRootLinePoint_comp (z : Ga ⟶ G) (f : G ⟶ H) (c : k) :
    splitRootLinePoint (z ≫ f) c = rationalPoints.map f (splitRootLinePoint z c) := by
  rw [splitRootLinePoint, splitRootLinePoint, rationalPoints.map_apply, Grp.comp_hom_hom,
    Category.assoc]

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem equivariant_comp_of_torusSquare
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ H}
    {a : characterLattice S} {z : Ga ⟶ G} {f : G ⟶ H} {τ : S ⟶ T}
    (hf : i ≫ f = CommGroupScheme.groupHom τ ≫ j)
    (hz : VectorGroup.IsTorusEquivariant i z a) :
    VectorGroup.IsTorusEquivariant (CommGroupScheme.groupHom τ ≫ j) (z ≫ f) a := by
  intro Z s c
  have heq := congrArg (· ≫ f.hom.hom) (hz Z s c)
  simpa only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ← Grp.comp_hom_hom, hf]
    using heq

omit [IsAffineHom H.X.hom] in
private theorem exists_splitRootLine_coordinates (hv : Function.Surjective v)
    (hmax : IsMaximalTorus B.i) (x : B.Apartment)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) :
    ∃ (z : Ga ⟶ G) (d : ℝ), VectorGroup.IsTorusEquivariant B.i z a ∧
      (RelativeRoot.subgroup B.i a).IsRepresentedBy z ∧
      ∀ c : k, x.val a (splitRootLinePoint z c) =
        IntegerValuation.additiveOrder v c + (d : WithTop ℝ) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨z, hz, hmono, hval⟩ := exists_rootParametrization_value_of_isSplitTorus
    G B.isConnectedReductive B.S hS B.i hmax (IntegerValuation.additiveOrder v)
    (IntegerValuation.order v) (IntegerValuation.additiveOrder_unit v)
    (IntegerValuation.additiveOrder_three_le_encard v hv) B.apartment ha
  obtain ⟨d, hd⟩ := hval x.val x.mem
  have hhigh := B.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem B.i hS
    (by simpa only [two_zsmul, two_nsmul] using B.two_nsmul_not_mem_split_relativeRoots hmax ha)
  have hroot : a ∈ roots B.i := relativeRoots_eq_roots B.i ▸ ha
  exact ⟨z, d, hz, hz.represents_root B.isConnectedReductive hS hmax hroot hhigh, hd⟩

/-- In the base charts, depth-zero source root groups at every real translate map into the
target sharp fixer. The same translation is sent through the given torus homomorphism. -/
theorem filtration_le_comap_sharpFixer_of_special
    (hv : Function.Surjective v) (hG : IsMaximalTorus B.i) (hH : IsMaximalTorus B'.i)
    {f : G ⟶ H} {τ : B.S ⟶ B'.S}
    (hf : B.i ≫ f = CommGroupScheme.groupHom τ ≫ B'.i)
    (x : B.Apartment) (y : B'.Apartment) (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x)
    (hK : B.oneStabilizer (B.apartmentMap x) ≤
      (B'.oneStabilizer (B'.apartmentMap y)).comap (rationalPoints.map f))
    (a : relativeRoots B.i) (w : V B.S) :
    B.apartment.filtration ((Submodule.Quotient.mk w : TranslationSpace B.i) +ᵥ x) a 0 ≤
      (B'.sharpFixer {((Submodule.Quotient.mk (cocharacterMapReal τ w) :
        TranslationSpace B'.i) +ᵥ y)}).comap (rationalPoints.map f) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : Smooth H.X.hom := B'.isConnectedReductive.smooth
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT := B'.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨z, d, hz, hrep, hval⟩ := B.exists_splitRootLine_coordinates hv hG x a.property
  have hcoord {p : rationalPoints G} (hp : p ∈ B.rootGroup a) :
      ∃ c : k, splitRootLinePoint z c = p := by
    apply exists_coordinate_of_mem_range
    rw [hrep.2]
    exact hp
  have hunit : ∃ t : kˣ, IntegerValuation.order v t = 1 := by
    simpa using IntegerValuation.exists_order_eq_int v hv 1
  obtain ⟨p₀, hp₀, hp₀ne, ht₀⟩ := B.exists_root_value_eq_zero_of_isSpecialPoint hunit hG hx a
  obtain ⟨c₀, hc₀⟩ := hcoord hp₀
  have hc₀ne : c₀ ≠ 0 := by
    intro heq
    apply hp₀ne
    rw [← hc₀, heq, splitRootLinePoint_zero]
  let t₀ := Units.mk0 c₀ hc₀ne
  change splitRootLinePoint z (t₀ : k) = p₀ at hc₀
  subst p₀
  obtain ⟨p, hp⟩ := B.hasOppositeFactorPairs a a.property _ hp₀ hp₀ne
  let ν := hp.coroot B.i hS a.property.1 hp₀ hp₀ne
  have hν : latticePairing B.S a ν = 2 := (hp.coroot_spec B.i hS a.property.1 hp₀ hp₀ne).1
  have hp₀fix : splitRootLinePoint z (t₀ : k) ∈ B.oneStabilizer (B.apartmentMap x) :=
    B.sharpFixer_le_oneStabilizer x
      (B.apartment.filtration_le_sharpFixer x a.property
        (KPApartmentData.mem_filtration.mpr ⟨hp₀, ht₀.ge⟩))
  have htarget₀ : rationalPoints.map f (splitRootLinePoint z (t₀ : k)) ∈
      torusRestrictedRootDepthSubgroup y.isValuation τ a 0 := by
    rw [← B'.apartment.restrictedRootGroupPoints_inf_reducedFixer_eq_depthZero
      B'.isConnectedReductive B'.isMaximalSplitTorus hS B'.hasOppositeFactorPairs
      τ a a.property.1 y]
    refine ⟨?_, B'.apartment.mem_reducedFixer.mpr (B'.mem_oneStabilizer.mp (hK hp₀fix)).2⟩
    rw [← splitRootLinePoint_comp]
    exact MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant _ _ _
      (equivariant_comp_of_torusSquare hf hz) _
      (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)
  obtain ⟨n, b, m, hinj, hrange, hm⟩ :=
    exists_torusRestrictionRootDepth_enumeration (i := B'.i) hT τ a
  have hb (j : Fin n) : b j ∈ relativeRoots B'.i := (hrange ▸ Set.mem_range_self j).1
  obtain ⟨q, hq, -⟩ := (mem_torusRestrictedRootDepthSubgroup_iff_existsUnique hS hT
    B'.hasOppositeFactorPairs y.isValuation τ a a.property.1 0 b m hinj hrange
    (fun j => (hm j).2) (rationalPoints.map f (splitRootLinePoint z (t₀ : k)))).mp htarget₀
  choose z' d' hz' hrep' hval' using
    fun j => B'.exists_splitRootLine_coordinates hv hH y (hb j)
  have hcoords (j : Fin n) : ∃ c : k, splitRootLinePoint (z' j) c = (q j : rationalPoints H) := by
    apply exists_coordinate_of_mem_range
    rw [(hrep' j).2]
    exact (q j).property.1
  choose c hc using hcoords
  have hprod : (List.ofFn fun j => splitRootLinePoint (z' j) (c j)).prod =
      rationalPoints.map f (splitRootLinePoint z (t₀ : k)) := by
    simpa only [hc] using hq
  intro g hg
  obtain ⟨s, hs⟩ := hcoord hg.1
  by_cases hs0 : s = 0
  · rw [← hs, hs0, splitRootLinePoint_zero]
    exact Subgroup.one_mem _
  let t := Units.mk0 s hs0
  let r : kˣ := t / t₀
  have hs' : splitRootLinePoint z (t : k) = g := hs
  have horder : x.val a (splitRootLinePoint z (t : k)) =
      (IntegerValuation.order v r : WithTop ℝ) := by
    have ht := (IntegerValuation.additiveOrder v).map_mul (r : k) (t₀ : k)
    rw [← Units.val_mul, show r * t₀ = t by simp [r]] at ht
    rw [hval, ht, add_assoc, ← hval, ht₀, add_zero, IntegerValuation.additiveOrder_unit]
  have hdepth : -eval B.S a w ≤ IntegerValuation.order v r := by
    rw [B.apartment.filtration_vadd x _ a 0, rootForm_mk, zero_sub,
      KPApartmentData.mem_filtration, ← hs', horder, WithTop.coe_le_coe] at hg
    exact hg.2
  change rationalPoints.map f g ∈ B'.sharpFixer _
  rw [← hs', ← splitRootLinePoint_orderedProduct_scale f τ hf hz ν hν b m
    (fun j => (hm j).2) z' hz' c t₀ t hprod]
  apply Subgroup.list_prod_mem
  intro g' hg'
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hg'
  apply B'.apartment.filtration_le_sharpFixer _ (hb j)
  rw [B'.apartment.filtration_vadd y _ ⟨b j, hb j⟩ 0, rootForm_mk,
    eval_cocharacterMapReal, (hm j).2, eval_nsmul_char, zero_sub, ← mul_neg,
    KPApartmentData.mem_filtration]
  have hbase : (0 : WithTop ℝ) ≤ y.val (b j) (splitRootLinePoint (z' j) (c j)) := by
    rw [hc]
    simpa only [mul_zero, WithTop.coe_zero] using (q j).property.2
  refine ⟨?_, ?_⟩
  · change _ ∈ (RelativeRoot.subgroup B'.i (b j)).carrier (Over.mk (𝟙 _))
    rw [← (hrep' j).2]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  · rw [hval', AddValuation.map_mul, AddValuation.map_pow, IntegerValuation.additiveOrder_unit,
      ← WithTop.coe_nsmul, add_assoc, ← hval']
    have hscaled :
        ((m j * -eval B.S a w : ℝ) : WithTop ℝ) ≤
          ((m j • IntegerValuation.order v r : ℝ) : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by
        simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_left hdepth (Nat.cast_nonneg (m j)))
    simpa only [add_zero] using add_le_add hscaled hbase

end Langlands.Geometry.Building.IntegerValuationBuildingData
