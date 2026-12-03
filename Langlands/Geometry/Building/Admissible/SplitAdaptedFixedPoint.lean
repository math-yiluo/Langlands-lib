import Langlands.Geometry.Building.Admissible.StabilizerTorusProof
import Langlands.Geometry.Building.IntegerValuationRetractionDistance
import Langlands.Geometry.Building.IntegerValuationBoundedBuildingOrbits
import Langlands.Geometry.Building.IntegerValuationOneStabilizerBounded
import Langlands.Geometry.Building.GenericVertexApartmentRigidity
import Langlands.Geometry.Building.SpecialPointExistence
import Langlands.Geometry.Building.SplitApartmentFiltrationBounds
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.SplitTorusCharacterBoundedness
import Langlands.BruhatTits.RationalPoints.BoundedSetOperations

/-! # Fixed points for images of enlarged stabilizers of split groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

namespace IntegerValuation

variable {k : Type u} [Field k] (v : Valuation k (WithZero (Multiplicative ℤ)))

private def extendedOrder (a : WithZero (Multiplicative ℤ)) : WithTop ℝ :=
  if a = 0 then ⊤ else ((-(Int.cast (WithZero.log (M := ℤ) a) : ℝ) : ℝ) : WithTop ℝ)

private theorem extendedOrder_le_iff (a b : WithZero (Multiplicative ℤ)) :
    extendedOrder a ≤ extendedOrder b ↔ b ≤ a := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp [extendedOrder, hb]
  by_cases hb : b = 0
  · simp [extendedOrder, ha, hb]
  rw [extendedOrder, extendedOrder, ite_eq_right ha, ite_eq_right hb, WithTop.coe_le_coe,
    neg_le_neg_iff, Int.cast_le, WithZero.log_le_log hb ha]

private theorem extendedOrder_mul (a b : WithZero (Multiplicative ℤ)) :
    extendedOrder (a * b) = extendedOrder a + extendedOrder b := by
  by_cases ha : a = 0
  · simp [ha, extendedOrder]
  by_cases hb : b = 0
  · simp [hb, extendedOrder]
  rw [extendedOrder, extendedOrder, extendedOrder, ite_eq_right ha, ite_eq_right hb,
    ite_eq_right (mul_ne_zero ha hb), ← WithTop.coe_add, WithTop.coe_inj, WithZero.log_mul ha hb,
    Int.cast_add, neg_add]

/-- The order on the whole field, with value `⊤` at zero. -/
def additiveOrder : AddValuation k (WithTop ℝ) :=
  AddValuation.of (fun a => extendedOrder (v a))
    (by simp [extendedOrder]) (by simp [extendedOrder])
    (fun a b => by
      rcases le_max_iff.mp (v.map_add a b) with h | h
      · exact min_le_of_left_le ((extendedOrder_le_iff _ _).mpr h)
      · exact min_le_of_right_le ((extendedOrder_le_iff _ _).mpr h))
    (fun a b => by rw [map_mul, extendedOrder_mul])

theorem additiveOrder_le_iff (a b : k) : additiveOrder v a ≤ additiveOrder v b ↔ v b ≤ v a :=
  extendedOrder_le_iff _ _

@[simp] theorem additiveOrder_unit (a : kˣ) :
    additiveOrder v (a : k) = ((order v a : ℝ) : WithTop ℝ) := by
  change extendedOrder (v a) = _
  rw [order, orderUnits_toAdd, extendedOrder, ite_eq_right (v.ne_zero_iff.mpr (Units.ne_zero a)),
    Int.cast_neg]

/-- Every integer occurs as the order of a unit for a surjective valuation. -/
theorem exists_order_eq_int (hv : Function.Surjective v) (n : ℤ) :
    ∃ a : kˣ, order v a = n := by
  obtain ⟨a, ha⟩ := hv (WithZero.exp (-n))
  have ha0 : a ≠ 0 := v.ne_zero_iff.mp (ha ▸ WithZero.exp_ne_zero)
  refine ⟨Units.mk0 a ha0, ?_⟩
  simp only [order, orderUnits_toAdd, Units.val_mk0, ha, WithZero.log_exp, neg_neg]

theorem additiveOrder_three_le_encard (hv : Function.Surjective v) :
    3 ≤ (Set.range (additiveOrder v)).encard := by
  have hinj : Function.Injective (fun n : ℤ => ((n : ℝ) : WithTop ℝ)) := by
    intro m n h
    exact_mod_cast WithTop.coe_injective h
  have hi := (Set.infinite_range_of_injective hinj).mono
    (t := Set.range (additiveOrder v)) (by
      rintro _ ⟨n, rfl⟩
      obtain ⟨a, ha⟩ := exists_order_eq_int v hv n
      exact ⟨(a : k), by rw [additiveOrder_unit, ha]⟩)
  rw [hi.encard_eq]
  exact le_top

theorem exists_additiveOrder_le (hv : Function.Surjective v) (r : ℝ) :
    ∃ a : k, a ≠ 0 ∧ additiveOrder v a ≤ (r : WithTop ℝ) := by
  obtain ⟨a, ha⟩ := exists_order_eq_int v hv ⌊r⌋
  refine ⟨(a : k), Units.ne_zero a, ?_⟩
  rw [additiveOrder_unit, ha, WithTop.coe_le_coe]
  exact Int.floor_le r

end IntegerValuation

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)

/-- A maximal torus itself represents its centralizer. -/
def centralizerIsoOfIsMaximalTorus (hmax : IsMaximalTorus B.i) : B.S.toGrp ≅ B.centralizer.Z :=
  (show (torusCentralizer B.i).IsRepresentedBy B.i from
    ⟨Over.mono_of_mono_left _,
      (maximalTorusCentralizer k G B.isConnectedReductive B.S B.i hmax).symm⟩).isoOfIsRepresentedBy
    B.centralizer.isRepresentedBy

section Boundedness

variable [ValuativeRel k] [v.Compatible]

private theorem splitTorus_kernel_bounded_aux {T : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine T.X.left] (hT : IsSplitTorus T) :
    IsAlgebraicallyBounded k T.X (characterValuationKernel v T : Set (rationalPoints T)) := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let : Fintype I := Fintype.ofFinite I
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) I).X.hom := isAffineHom_splitTorus _ _
  let : IsAffine (splitTorus (Spec (CommRingCat.of k)) I).X.left :=
    isAffine_of_isAffineHom (splitTorus (Spec (CommRingCat.of k)) I).X.hom
  have hbound := splitTorus.isAlgebraicallyBounded_of_unitCoordinates I
    (rationalPoints.map e.hom '' (characterValuationKernel v T : Set (rationalPoints T))) (by
      rintro _ ⟨p, hp, rfl⟩ i
      let χ : rationalCharacters (splitTorus (Spec (CommRingCat.of k)) I) :=
        Additive.ofMul (CommGroupScheme.groupHom (splitTorus.proj _ I i))
      have h := mem_characterValuationKernel.mp
        (IntegerValuation.map_mem_characterValuationKernel v e.hom hp) χ
      change v (splitTorus.affinePointsEquiv I (𝟙 _) (rationalPoints.map e.hom p) i : k) = 1 at h
      exact le_antisymm
        ((ValuativeRel.valuation k).vle_one_iff.mp (v.vle_one_iff.mpr h.le))
        ((ValuativeRel.valuation k).one_vle_iff.mp (v.one_vle_iff.mpr h.ge)))
  apply (hbound.image_rationalPointsMap e.inv).mono
  intro p hp
  refine ⟨rationalPoints.map e.hom p, ⟨p, hp, rfl⟩, ?_⟩
  have h : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 T.X := by
    rw [← Grp.comp_hom_hom, e.hom_inv_id]
    rfl
  simp only [rationalPoints.map_apply, Category.assoc, h, Category.comp_id]

/-- Point one-stabilizers are algebraically bounded for split groups and normalized valuations. -/
theorem isAlgebraicallyBounded_oneStabilizer_of_isMaximalTorus (hv : Function.Surjective v)
    (hmax : IsMaximalTorus B.i) (x : B.ReducedBuilding) :
    IsAlgebraicallyBounded k G.X (B.oneStabilizer x : Set (rationalPoints G)) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsClosedImmersion B.centralizer.j.hom.hom.left := B.centralizer.isClosedSubgroup
  let : IsAffine B.centralizer.Z.X.left := isAffine_of_isAffineHom B.centralizer.j.hom.hom.left
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hZ := hS.of_iso (B.centralizerIsoOfIsMaximalTorus hmax).symm
  refine B.isAlgebraicallyBounded_oneStabilizer
    ((splitTorus_kernel_bounded_aux (v := v) hZ).image_rationalPointsMap B.centralizer.j)
    (fun w a ha => ?_) x
  exact B.apartment.isAlgebraicallyBounded_filtration_of_isSplitTorus G B.isConnectedReductive
    B.S hS B.i hmax (IntegerValuation.additiveOrder v) (IntegerValuation.order v)
    (IntegerValuation.additiveOrder_unit v) (IntegerValuation.additiveOrder_three_le_encard v hv)
    (fun p q => v.vle_iff_le.trans (IntegerValuation.additiveOrder_le_iff v q p).symm)
    (IntegerValuation.exists_additiveOrder_le v hv) w a ha 0

end Boundedness

/-- A split source has a special enlarged point whose stabilizer fixes an enlarged target point. -/
theorem exists_special_pair_with_nested_stabilizers (hv : Function.Surjective v)
    (hG : IsMaximalTorus B.i) (hH : IsMaximalTorus B'.i) (f : G ⟶ H) :
    ∃ (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding),
      B.IsSpecialPoint x.1 ∧
        B.enlargedStabilizer x ≤ (B'.enlargedStabilizer y).comap (rationalPoints.map f) := by
  let := ValuativeRel.ofValuation v
  let : v.Compatible := Valuation.Compatible.ofValuation v
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hunit : ∃ t : kˣ, IntegerValuation.order v t = 1 := by
    simpa using IntegerValuation.exists_order_eq_int v hv 1
  obtain ⟨x₀, hx⟩ := (B.isAffineRootSystemWithRankZero_affineRoots hunit).exists_isSpecialPoint
  let x : B.EnlargedBuilding := (B.apartmentMap x₀, 0)
  let K := (B.enlargedStabilizer x).map (rationalPoints.map f)
  have hK : IsAlgebraicallyBounded k H.X (K : Set (rationalPoints H)) := by
    change IsAlgebraicallyBounded k H.X (rationalPoints.map f '' (B.enlargedStabilizer x : Set _))
    rw [B.enlargedStabilizer_eq_oneStabilizer]
    exact (B.isAlgebraicallyBounded_oneStabilizer_of_isMaximalTorus hv hG x.1).image_rationalPointsMap f
  let b₀ : B'.Apartment := Classical.choice inferInstance
  have hP : IsAlgebraicallyBounded k H.X (B'.sharpFixer {b₀} : Set (rationalPoints H)) :=
    (B'.isAlgebraicallyBounded_oneStabilizer_of_isMaximalTorus hv hH (B'.apartmentMap b₀)).mono
      (B'.sharpFixer_le_oneStabilizer b₀)
  obtain ⟨d, hsmul, hapt, hret⟩ := B'.exists_retractionDistance hunit
  have hcommon := B'.hasCommonApartments hunit
  obtain ⟨m, _, hc, hNPC, hi⟩ := B'.exists_metric_of_retractionDistance hcommon hsmul hapt hret
  let : MetricSpace B'.ReducedBuilding := m
  let : CompleteSpace B'.ReducedBuilding := hc
  let : IsIsometricSMul (rationalPoints H) B'.ReducedBuilding := hi
  obtain ⟨y, hy⟩ := B'.exists_fixed_of_commonApartments hNPC hcommon b₀ hP K hK
  refine ⟨x, (y, 0), B.apartment.isSpecialBuildingPoint_apartmentMap hx, ?_⟩
  rw [B.enlargedStabilizer_eq_oneStabilizer, B'.enlargedStabilizer_eq_oneStabilizer]
  intro g hg
  obtain ⟨hgn, -⟩ := B.mem_oneStabilizer.mp hg
  exact B'.mem_oneStabilizer.mpr ⟨IntegerValuation.map_mem_characterValuationKernel v f hgn,
    hy _ ⟨g, by rwa [B.enlargedStabilizer_eq_oneStabilizer], rfl⟩⟩

end IntegerValuationBuildingData

end Langlands.Geometry.Building
