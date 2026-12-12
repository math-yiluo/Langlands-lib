import Langlands.BaseChange.Unitary.SimilitudeAdjointTwistProof
import Langlands.Geometry.Building.CocharacterUniformizerProof
import Langlands.GroupScheme.IntegralModel.SchematicClosure
import Langlands.Representation.Plancherel.SplitComponentKernelProof

/-! # The torus level and uniformizer representatives -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.Geometry.Building
open Langlands.GroupScheme Langlands.GroupScheme.CocharacterUniformizer Langlands.Plancherel
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {B : BorelData G} {BH : BorelData H} (M : RationalBorelModel k B)

/-- Field points of the maximal torus identify with the specified point subgroup. -/
def torusPointEquiv : rationalPoints M.torus.toGrp ≃* B.borel.M :=
  MulEquiv.ofBijective M.torusPoints ⟨by
    let h := M.isBorelPair.2.2.1.mono_overHom
    intro x y he
    exact (cancel_mono (M.torusToBorel ≫ M.borelMap).hom.hom).mp
      (M.points.injective (congrArg Subtype.val he)), M.torusPoints_surjective⟩

theorem torusPoints_mem_torusLevel_iff (x : rationalPoints M.torus.toGrp) :
    M.torusPoints x ∈ B.torusLevel.subgroup ↔ x ∈ M.torusModel.integralPoints := by
  change M.points (rationalPoints.map (M.torusToBorel ≫ M.borelMap) x) ∈ B.level.subgroup ↔ _
  rw [← M.level_eq, M.torusModelHom.integralPoints_eq_comap M.integralTorus_closed]
  constructor
  · rintro ⟨y, hy, he⟩
    change rationalPoints.map (M.torusToBorel ≫ M.borelMap) x ∈ M.model.integralPoints
    rwa [← M.points.injective he]
  · intro hx
    exact ⟨_, hx, rfl⟩

/-- The torus model's integral point image is the common character norm kernel. -/
theorem torusIntegralPoints_eq_normKernel :
    M.torusModel.integralPoints = rationalCommonNormKernel M.torus.toGrp := by
  let := M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine M.torus.X.left := isAffine_of_isAffineHom M.torus.X.hom
  refine le_antisymm ?_ (fun _ hx => M.mem_torusModel_integralPoints hx)
  rw [← characterValuationKernel_eq_rationalCommonNormKernel]
  exact M.torusModel.integralPoints_le_characterValuationKernel fun x => x.property

section Uniformizer

variable {S : FieldCommGroup k} (a : S.toGrp ⟶ M.torus.toGrp)

private theorem splitSection_mem_normKernel_iff (hs : IsSplitTorus S.toGrp)
    (c : Multiplicative (cocharacterLattice S)) :
    latticeSection k S c ∈ rationalCommonNormKernel S.toGrp ↔ c = 1 := by
  constructor
  · intro h
    have huniq := (isUniformizerLatticeSection k S hs).2.2 (1 : rationalPoints S.toGrp)
    exact huniq.unique (by simpa only [one_mul, Subgroup.inv_mem_iff] using h) (by simp)
  · rintro rfl
    rw [map_one]
    exact Subgroup.one_mem _

/-- A split cocharacter of the maximal torus has integral uniformizer value
precisely when it is the trivial cocharacter. -/
theorem map_latticeSection_mem_torusIntegralPoints_iff (ha : IsSplitSubtorus a)
    (c : Multiplicative (cocharacterLattice S)) :
    rationalPoints.map a (latticeSection k S c) ∈ M.torusModel.integralPoints ↔ c = 1 := by
  let h := M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
  let := h.isAffineHom
  let := h.smooth
  have hr := RenardCartan.comap_rationalCommonNormKernel_eq_of_finiteIndex a
    (CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict a
      ⟨ha, isCentral_to_commGroupScheme a⟩)
  rw [M.torusIntegralPoints_eq_normKernel]
  change latticeSection k S c ∈ (rationalCommonNormKernel M.torus.toGrp).comap
    (rationalPoints.map a) ↔ _
  rw [hr]
  exact splitSection_mem_normKernel_iff ha.1 c

/-- A point of the maximal torus is an integral point times the image of
a split cocharacter evaluated at the uniformizer. -/
theorem exists_mul_inv_latticeSection_mem_torusIntegralPoints (ha : IsMaximalSplitTorus a)
    (x : rationalPoints M.torus.toGrp) :
    ∃ c : Multiplicative (cocharacterLattice S),
      x * (rationalPoints.map a (latticeSection k S c))⁻¹ ∈ M.torusModel.integralPoints := by
  have hspecial : IsTorus ((GroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[k] 𝓀[k])).obj M.torusModel.group) :=
    (M.integralTorus_isTorus.baseChange (Spec.algebraMap ↥𝒪[k] 𝓀[k])).isTorus
  obtain ⟨s, hs⟩ := M.torusModel.exists_mul_inv_mem_integralPoints_of_isTorus_special
    M.isBorelPair.2.1 hspecial a ha x
  obtain ⟨c, hc, _⟩ := (isUniformizerLatticeSection k S ha.1.1).2.2 s
  refine ⟨c, ?_⟩
  have hmul := M.torusModel.integralPoints.mul_mem hs
    (M.mem_torusModel_integralPoints (rationalCommonNormKernel_le_comap a hc))
  simpa only [map_mul, map_inv, ← mul_assoc, inv_mul_cancel_right] using hmul

end Uniformizer

private theorem map_latticeSection (T S : FieldCommGroup k) (f : S.toGrp ⟶ T.toGrp)
    (c : Multiplicative (cocharacterLattice S)) :
    rationalPoints.map f (latticeSection k S c) =
      latticeSection k T (Multiplicative.ofAdd (Additive.ofMul (Additive.toMul c.toAdd ≫ f))) := by
  let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm
    (SplitTorusValuation.uniformizerUnit k)
  change (x ≫ (Additive.toMul c.toAdd).hom.hom) ≫ f.hom.hom =
    x ≫ (Additive.toMul c.toAdd ≫ f).hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

private theorem latticeSection_eq_one_of_integral (c : Multiplicative (cocharacterLattice M.torus))
    (hc : latticeSection k M.torus c ∈ M.torusModel.integralPoints) :
    latticeSection k M.torus c = 1 := by
  let h := M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
  let := h.isAffineHom
  let := h.smooth
  let : IsAffine M.torus.X.left := isAffine_of_isAffineHom M.torus.X.hom
  obtain ⟨S, a, ha⟩ := exists_largestSplitSubtorus M.torus
  obtain ⟨g, hg, _⟩ := ha.2 (Gm _) (Additive.toMul c.toAdd) isSplitTorus_gm
  let d : Multiplicative (cocharacterLattice S) := Multiplicative.ofAdd (Additive.ofMul g)
  have hd : rationalPoints.map a (latticeSection k S d) = latticeSection k M.torus c := by
    rw [map_latticeSection, show Additive.toMul d.toAdd = g from rfl, hg]
    rfl
  have hd1 := (M.map_latticeSection_mem_torusIntegralPoints_iff a ha.1 d).mp (hd.symm ▸ hc)
  rw [← hd, hd1, map_one, map_one]

variable {M} {N : RationalBorelModel k BH} {q : M.torus.toGrp ⟶ N.torus.toGrp}

/-- A rationally surjective torus homomorphism extending over the specified
torus models is surjective on their integral-point images. -/
theorem exists_integral_lift_of_surjective (φ : M.torusModel.Hom N.torusModel q)
    (hq : Function.Surjective (rationalPoints.map q)) {y : rationalPoints N.torus.toGrp}
    (hy : y ∈ N.torusModel.integralPoints) :
    ∃ x ∈ M.torusModel.integralPoints, rationalPoints.map q x = y := by
  let h := M.isBorelPair.2.1.isConnectedReductive_of_fieldSplitting
  let := h.isAffineHom
  let := h.smooth
  let : IsAffine M.torus.X.left := isAffine_of_isAffineHom M.torus.X.hom
  obtain ⟨S, a, ha⟩ := exists_largestSplitSubtorus M.torus
  obtain ⟨x, hx⟩ := hq y
  obtain ⟨c, hc⟩ := M.exists_mul_inv_latticeSection_mem_torusIntegralPoints a ha.isMaximalSplitTorus x
  let s := rationalPoints.map a (latticeSection k S c)
  let t := x * s⁻¹
  have ht : t ∈ M.torusModel.integralPoints := hc
  have hp : y = rationalPoints.map q t * rationalPoints.map q s := by
    rw [← map_mul, show t * s = x by simp [t, mul_assoc], hx]
  have hs : rationalPoints.map q s ∈ N.torusModel.integralPoints := by
    have hm := N.torusModel.integralPoints.mul_mem
      (N.torusModel.integralPoints.inv_mem (φ.map_mem_integralPoints ht)) hy
    rwa [hp, inv_mul_cancel_left] at hm
  have he : rationalPoints.map q s = 1 := by
    change rationalPoints.map q (rationalPoints.map a (latticeSection k S c)) = 1
    rw [← rationalPoints.map_comp_apply, map_latticeSection]
    apply N.latticeSection_eq_one_of_integral
    rwa [← map_latticeSection, rationalPoints.map_comp_apply]
  exact ⟨t, ht, by simpa only [he, mul_one] using hp.symm⟩

/-- The induced homomorphism between the actual point tori. -/
def torusPointMap (q : M.torus.toGrp ⟶ N.torus.toGrp) : B.borel.M →* BH.borel.M :=
  N.torusPoints.comp ((rationalPoints.map q).comp M.torusPointEquiv.symm.toMonoidHom)

theorem torusPointMap_on_points (q : M.torus.toGrp ⟶ N.torus.toGrp) :
    (torusPointMap q).comp M.torusPoints = N.torusPoints.comp (rationalPoints.map q) := by
  apply MonoidHom.ext
  intro x
  change N.torusPoints (rationalPoints.map q (M.torusPointEquiv.symm (M.torusPointEquiv x))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem torusPointMap_torusLevel (φ : M.torusModel.Hom N.torusModel q)
    (hq : Function.Surjective (rationalPoints.map q)) :
    B.torusLevel.subgroup.map (torusPointMap q) = BH.torusLevel.subgroup := by
  ext y
  obtain ⟨y', rfl⟩ := N.torusPoints_surjective y
  rw [N.torusPoints_mem_torusLevel_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨x', rfl⟩ := M.torusPoints_surjective x
    have hx' := (M.torusPoints_mem_torusLevel_iff x').mp hx
    have h := DFunLike.congr_fun (torusPointMap_on_points q) x'
    have he' : rationalPoints.map q x' = y' := N.torusPointEquiv.injective (h.symm.trans he)
    rw [← he']
    exact φ.map_mem_integralPoints hx'
  · intro hy
    obtain ⟨x, hx, rfl⟩ := exists_integral_lift_of_surjective φ hq hy
    exact ⟨M.torusPoints x, (M.torusPoints_mem_torusLevel_iff x).mpr hx,
      DFunLike.congr_fun (torusPointMap_on_points q) x⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel
