import Langlands.GroupScheme.IntegralModel.AffineWeilCongruence
import Langlands.GroupScheme.Examples.SU3RootUnitaryCanonicalWeilPoints
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # Congruence subgroups of the restricted unitary lattice models

An integral section of the model of an integral chart of `U_{L/K}` over `O` becomes trivial
modulo an ideal `J` of `O` exactly when its bilinear coordinates lie in `J`. For the
restriction from `O` to a local ring `A` the `n`-th congruence kernel is therefore cut out by
the ideal `𝔪_A^n O`. When `s ≤ 2r`, `𝔪_A^n O = (t)` and `ω(t) = m ∈ ℤ`, the `n`-th congruence
subgroup of the restricted lattice model `X_{r,s}` is the integral-point group of the restricted
lattice model `X_{r+m,s+m}` (the lattice bases and the central generator at depth `r + m`,
`s + m` are those at depth `r`, `s` multiplied by `ϖ^m`).
-/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 3000

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry.PointTopology

namespace SU3Root

/-! ### Rescaling the chart coordinates -/

section FieldPoint

variable {k : Type u} {L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {I : Type u} [Fintype I]

/-- If the basis and the central generator of `D'` are those of `D` multiplied by `c`, and the
trace-one elements agree, then the field point of `D` with coordinates `(c a, c b)` is the
field point of `D'` with coordinates `(a, b)`. -/
theorem fieldPoint_mul_eq (D D' : CoordinateData k L I) (c : k)
    (hbasis : ∀ i, D'.basis i = algebraMap k L c * D.basis i)
    (hcenter : D'.center = algebraMap k L c * D.center) (htrace : D'.traceOne = D.traceOne)
    (a : I → k) (b : k) :
    fieldPoint D (fun i => c * a i) (c * b) = fieldPoint D' a b := by
  have hfirst : (fieldPoint D (fun i => c * a i) (c * b)).first = (fieldPoint D' a b).first := by
    rw [first_fieldPoint, first_fieldPoint]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbasis, map_mul]
    ring
  apply Parameters.ext
  · exact hfirst
  · rw [second_fieldPoint, second_fieldPoint D', hfirst, hcenter, htrace, map_mul]
    ring

end FieldPoint

/-! ### Chart sections modulo an ideal -/

namespace IntegralChart

open BilinearCoordinate IntegralModel

section Chart

variable {O K L : Type u} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L] {I : Type u} [Fintype I] (C : IntegralChart O K L I)

/-- **Chart sections modulo an ideal.** An integral section of the model of an integral chart
becomes trivial over `O / J` exactly when its bilinear coordinates lie in `J`. -/
theorem affinePointMap_ofId_eq_one_iff (J : Ideal O) (y : C.model.integralSections) :
    C.group.affinePointMap (CommAlgCat.ofHom (Algebra.ofId O (O ⧸ J)))
        (AffineWeil.sectionsCoeffEquiv O C.group y) = 1 ↔
      (∀ i, (C.integralCoordinatesEquiv y).vec i ∈ J) ∧
        (C.integralCoordinatesEquiv y).scalar ∈ J := by
  let Q : CommAlgCat.{u} (CommRingCat.of O) := CommAlgCat.of (CommRingCat.of O) (O ⧸ J)
  set a : (algSpec (CommRingCat.of O)).obj (op Q) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of O))) :=
    (algSpec (CommRingCat.of O)).map (CommAlgCat.ofHom (Algebra.ofId O (O ⧸ J))).op ≫
      (ringTestSelfIso O).hom with ha_def
  have hs : AffineWeil.sectionsCoeffEquiv O C.group y = (ringTestSelfIso O).hom ≫ y := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]
    exact (Category.id_comp _).symm
  have ha : C.group.affinePointMap (CommAlgCat.ofHom (Algebra.ofId O (O ⧸ J)))
      (AffineWeil.sectionsCoeffEquiv O C.group y) = a ≫ y := by
    rw [affinePointMap_apply, hs, ha_def, Category.assoc]
  have hzero : ∀ z : ((algΓ (CommRingCat.of O)).obj (Over.mk (𝟙 _))).unop,
      ((algΓ (CommRingCat.of O)).map a).unop.hom z = 0 ↔
        identitySectionsEquiv (CommRingCat.of O) z ∈ J := by
    intro z
    let e := Corepresented.affineSectionsAlgEquiv Q
    have hcomp : ((e.toAlgHom.comp ((algΓ (CommRingCat.of O)).map a).unop.hom).comp
        (identitySectionsEquiv (CommRingCat.of O)).symm.toAlgHom : O →ₐ[O] O ⧸ J) =
          Ideal.Quotient.mkₐ O J :=
      Subsingleton.elim _ _
    have key : ∀ w : O, e (((algΓ (CommRingCat.of O)).map a).unop.hom
        ((identitySectionsEquiv (CommRingCat.of O)).symm w)) = Ideal.Quotient.mk J w :=
      fun w => DFunLike.congr_fun hcomp w
    have hz := key (identitySectionsEquiv (CommRingCat.of O) z)
    rw [AlgEquiv.symm_apply_apply] at hz
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hz]
    exact (map_eq_zero_iff e e.injective).symm
  rw [ha]
  refine (MulEquiv.map_eq_one_iff
    (BilinearCoordinate.pointsEquiv (CommRingCat.of O) C.coeff _)).symm.trans ?_
  rw [BilinearCoordinate.pointsEquiv_naturality]
  simp only [vec_integralCoordinatesEquiv, scalar_integralCoordinatesEquiv, ← hzero]
  constructor
  · intro h
    exact ⟨fun i => congrFun (congrArg Coordinates.vec h) i, congrArg Coordinates.scalar h⟩
  · rintro ⟨hv, hsc⟩
    apply Coordinates.ext
    · funext i
      exact hv i
    · exact hsc

end Chart

/-! ### Congruence subgroups of restricted charts -/

section Weil

attribute [local instance] canonicalWeilPoints_unitaryAffine canonicalWeilPoints_unitaryFinite
  canonicalWeilPoints_modelSmooth

variable (A F O K L : Type u)
  [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra A O] [Algebra A K] [Algebra F K]
  [IsScalarTower A O K] [IsScalarTower A F K]
  [Module.Finite A O] [Module.Projective A O] [IsLocalRing A]
  [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  {I : Type u} [Fintype I] (C : IntegralChart O K L I)

/-- **Congruence kernels of a restricted chart.** An integral section of the restriction of a
chart model lies in the `n`-th congruence kernel exactly when its chart coordinates lie in
`𝔪_A^n O`. -/
theorem mem_congruenceKernelAt_canonicalWeilModel_iff (n : ℕ+)
    (x : (C.canonicalWeilModel A F O K L).integralSections) :
    x ∈ (C.canonicalWeilModel A F O K L).congruenceKernelAt n ↔
      (∀ i, (C.canonicalWeilIntegralCoordinatesEquiv A F O K L x).vec i ∈
          ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)).map (algebraMap A O)) ∧
        (C.canonicalWeilIntegralCoordinatesEquiv A F O K L x).scalar ∈
          ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)).map (algebraMap A O) :=
  (AffineWeilGeneric.mem_congruenceKernelAt_iff A F O K C.model n x).trans
    (C.affinePointMap_ofId_eq_one_iff _ _)

/-- **Congruence subgroups of a restricted chart.** A rational point lies in the `n`-th
congruence subgroup of the restriction of a chart model exactly when it is the field point
of the chart with coordinates in `𝔪_A^n O`. -/
theorem mem_congruenceSubgroupAt_canonicalWeilModel_iff (n : ℕ+)
    (g : rationalPoints (canonicalWeilGroup A F O K L)) :
    g ∈ (C.canonicalWeilModel A F O K L).congruenceSubgroupAt n ↔
      ∃ (a : I → O) (b : O),
        (∀ i, a i ∈ ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)).map (algebraMap A O)) ∧
          b ∈ ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)).map (algebraMap A O) ∧
            canonicalWeilRationalPointsEquiv A F O K L g =
              fieldPoint C.data (fun i => algebraMap O K (a i)) (algebraMap O K b) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := (C.mem_congruenceKernelAt_canonicalWeilModel_iff A F O K L n x).mp hx
    exact ⟨_, _, hx'.1, hx'.2, C.canonicalWeilRationalPointsEquiv_integralPointMap A F O K L x⟩
  · rintro ⟨a, b, ha, hb, hg⟩
    let x := (C.canonicalWeilIntegralCoordinatesEquiv A F O K L).symm ⟨a, b⟩
    have hxc : C.canonicalWeilIntegralCoordinatesEquiv A F O K L x = ⟨a, b⟩ :=
      MulEquiv.apply_symm_apply _ _
    refine ⟨x, ?_, ?_⟩
    · apply (C.mem_congruenceKernelAt_canonicalWeilModel_iff A F O K L n x).mpr
      rw [hxc]
      exact ⟨ha, hb⟩
    · apply (canonicalWeilRationalPointsEquiv A F O K L).injective
      rw [C.canonicalWeilRationalPointsEquiv_integralPointMap A F O K L x, hxc]
      exact hg.symm

end Weil

end IntegralChart

/-! ### Shifting lattice depths by an integer -/

namespace IsRamifiedQuadraticValuation

section Shift

variable {O K L : Type u} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  {ω : AddValuation L (WithTop ℝ)} (hω : IsRamifiedQuadraticValuation K L ω)

/-- Shifting the depth by an integer `m` multiplies the lattice basis by `ϖ^m`. -/
theorem latticeBasis_add_int (r : ℝ) (m : ℤ) (i : Fin 2) :
    hω.latticeBasis (r + m) i =
      algebraMap K L (hω.baseUniformizer ^ m) * hω.latticeBasis r i := by
  have hv : ∀ j : Fin 2, vecExponent r (r + m) j = m := by
    rw [Fin.forall_fin_two, vecExponent_zero, vecExponent_one, Int.ceil_add_intCast,
      show r + (m : ℝ) - 1 / 2 = (r - 1 / 2) + m by ring, Int.ceil_add_intCast]
    constructor <;> ring
  rw [hω.latticeBasis_eq_mul r (r + m) i, hv i]

/-- Shifting the central depth by an integer `m` multiplies the central generator by
`ϖ^m`. -/
theorem latticeCenter_add_int (s : ℝ) (m : ℤ) :
    hω.latticeCenter (s + m) = algebraMap K L (hω.baseUniformizer ^ m) * hω.latticeCenter s := by
  have hv : ⌈s + (m : ℝ) + mu K L ω - hω.traceZeroValue⌉ -
      ⌈s + mu K L ω - hω.traceZeroValue⌉ = m := by
    rw [show s + (m : ℝ) + mu K L ω - hω.traceZeroValue =
      (s + mu K L ω - hω.traceZeroValue) + m by ring, Int.ceil_add_intCast]
    ring
  rw [hω.latticeCenter_eq_mul s (s + m), hv]

/-- Scaling both sets of coefficients by `ϖ^m` in `latticeData r s` gives the same field
point as using the original coefficients in `latticeData (r + m) (s + m)`, for every integer
`m`. This is an identity of the raw lattice data. The integral chart `latticeChart r s` has
the data `latticeData r (min s (2r))`. If `s ≤ 2r` and `s + m ≤ 2(r + m)`, both minima take
their first argument, so the data of the charts at depths `(r, s)` and `(r + m, s + m)` are
the raw lattice data at these depths and the identity specializes to these charts. These two
inequalities are sufficient for this specialization, not necessary. For `m ≥ 0` the second
inequality follows from the first; for negative `m` it can fail when the first holds (for
example `r = s = 0`, `m = -1`). -/
theorem fieldPoint_latticeData_add_int (r s : ℝ) (m : ℤ) (a : ULift.{u} (Fin 2) → K) (b : K) :
    fieldPoint (hω.latticeData r s) (fun i => hω.baseUniformizer ^ m * a i)
        (hω.baseUniformizer ^ m * b) =
      fieldPoint (hω.latticeData (r + m) (s + m)) a b :=
  fieldPoint_mul_eq (hω.latticeData r s) (hω.latticeData (r + m) (s + m))
    (hω.baseUniformizer ^ m)
    (fun i => by rw [hω.latticeData_basis, hω.latticeData_basis, hω.latticeBasis_add_int])
    (by rw [hω.latticeData_center, hω.latticeData_center, hω.latticeCenter_add_int]) rfl a b

variable (hO : IsValuationIntegers O K ω)

omit [IsDomain O] in
include hO in
/-- If `ω(t) = m`, an element of `O` is a multiple of `t` exactly when its image in `K` is
`ϖ^m` times an element of `O`. -/
theorem mem_span_singleton_iff_zpow_mul (t : O) (m : ℤ)
    (ht : ω (algebraMap K L (algebraMap O K t)) = ((m : ℝ) : WithTop ℝ)) (a : O) :
    a ∈ Ideal.span {t} ↔
      ∃ a' : O, algebraMap O K a = hω.baseUniformizer ^ m * algebraMap O K a' := by
  have hϖ := hω.baseUniformizer_ne_zero
  let u : K := hω.baseUniformizer ^ (-m) * algebraMap O K t
  have hu0 : ω (algebraMap K L u) = 0 := by
    change ω (algebraMap K L (hω.baseUniformizer ^ (-m) * algebraMap O K t)) = 0
    rw [map_mul, ω.map_mul, hω.omega_baseUniformizer_zpow, ht, ← WithTop.coe_add,
      ← WithTop.coe_zero, WithTop.coe_eq_coe]
    push_cast
    ring
  have hu : u ≠ 0 := by
    intro h
    rw [h, map_zero, ω.map_zero] at hu0
    simp at hu0
  have hu1 : ω (algebraMap K L u⁻¹) = 0 := by
    have h := congrArg (fun z => ω (algebraMap K L z)) (mul_inv_cancel₀ hu)
    simp only [map_mul, ω.map_mul, hu0, zero_add, map_one, ω.map_one] at h
    exact h
  have ht' : algebraMap O K t = hω.baseUniformizer ^ m * u := by
    change algebraMap O K t =
      hω.baseUniformizer ^ m * (hω.baseUniformizer ^ (-m) * algebraMap O K t)
    rw [← mul_assoc, ← zpow_add₀ hϖ, add_neg_cancel, zpow_zero, one_mul]
  obtain ⟨u₀, hu₀⟩ := hO.exists_eq (a := u) (le_of_eq hu0.symm)
  obtain ⟨u₁, hu₁⟩ := hO.exists_eq (a := u⁻¹) (le_of_eq hu1.symm)
  constructor
  · intro ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    refine ⟨y * u₀, ?_⟩
    rw [map_mul, map_mul, ht', hu₀]
    ring
  · rintro ⟨a', ha'⟩
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨u₁ * a', IsFractionRing.injective O K ?_⟩
    rw [map_mul, map_mul, ht', hu₁, ha']
    linear_combination (hω.baseUniformizer ^ m * algebraMap O K a') * inv_mul_cancel₀ hu

omit [IsDomain O] in
include hO in
/-- **Field points with coordinates in `(t)`.** If `ω(t) = m` and `s ≤ 2r`, the field points
of the lattice chart at depths `(r, s)` whose coordinates lie in `t O` form exactly
`X(K)_{r+m} · Z(K)_{s+m}`. -/
theorem exists_fieldPoint_span_iff (r s : ℝ) (hs : s ≤ 2 * r) (t : O) (m : ℤ)
    (ht : ω (algebraMap K L (algebraMap O K t)) = ((m : ℝ) : WithTop ℝ))
    (p : rationalParameters K L) :
    (∃ (a : ULift.{u} (Fin 2) → O) (b : O), (∀ i, a i ∈ Ideal.span {t}) ∧
        b ∈ Ideal.span {t} ∧
          p = fieldPoint (hω.latticeData r s) (fun i => algebraMap O K (a i))
            (algebraMap O K b)) ↔
      p ∈ hω.filtrationProduct (r + m) (s + m) := by
  have hm : (0 : ℝ) ≤ m := by
    have h := hO.nonneg t
    rw [ht] at h
    exact WithTop.coe_nonneg.mp h
  rw [← hω.exists_fieldPoint_iff hO (r + m) (s + m) (by linarith)]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    choose a' ha' using fun i =>
      (hω.mem_span_singleton_iff_zpow_mul hO t m ht (a i)).mp (ha i)
    obtain ⟨b', hb'⟩ := (hω.mem_span_singleton_iff_zpow_mul hO t m ht b).mp hb
    refine ⟨a', b', ?_⟩
    simp only [ha', hb']
    exact hω.fieldPoint_latticeData_add_int r s m _ _
  · rintro ⟨a', b', rfl⟩
    have hval : ∀ x : O,
        0 ≤ ω (algebraMap K L (hω.baseUniformizer ^ m * algebraMap O K x)) := by
      intro x
      rw [map_mul, ω.map_mul, hω.omega_baseUniformizer_zpow]
      exact add_nonneg (WithTop.coe_nonneg.mpr hm) (hO.nonneg x)
    choose a ha using fun i => hO.exists_eq (hval (a' i))
    obtain ⟨b, hb⟩ := hO.exists_eq (hval b')
    refine ⟨a, b,
      fun i => (hω.mem_span_singleton_iff_zpow_mul hO t m ht (a i)).mpr ⟨a' i, ha i⟩,
      (hω.mem_span_singleton_iff_zpow_mul hO t m ht b).mpr ⟨b', hb⟩, ?_⟩
    simp only [ha, hb]
    exact (hω.fieldPoint_latticeData_add_int r s m _ _).symm

end Shift

/-! ### Congruence subgroups of the restricted lattice models -/

section Congruence

open IntegralChart

attribute [local instance] canonicalWeilPoints_unitaryAffine canonicalWeilPoints_unitaryFinite
  canonicalWeilPoints_modelSmooth

variable (A F O K L : Type u)
  [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra A O] [Algebra A K] [Algebra F K]
  [IsScalarTower A O K] [IsScalarTower A F K]
  [Module.Finite A O] [Module.Projective A O] [IsLocalRing A]
  [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  {ω : AddValuation L (WithTop ℝ)}
  (hω : IsRamifiedQuadraticValuation K L ω)
  (hO : IsValuationIntegers O K ω)

/-- **Congruence subgroups of the restricted lattice models.** If `𝔪_A^n O = t O` with
`ω(t) = m` and `s ≤ 2r`, the `n`-th congruence subgroup of the restriction of `X_{r,s}` is the
integral-point group of the restriction of `X_{r+m,s+m}`. -/
theorem congruenceSubgroupAt_canonicalWeilLatticeModel (r s : ℝ) (hs : s ≤ 2 * r) (n : ℕ+)
    (t : O) (m : ℤ)
    (hJ : ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)).map (algebraMap A O) = Ideal.span {t})
    (ht : ω (algebraMap K L (algebraMap O K t)) = ((m : ℝ) : WithTop ℝ)) :
    (hω.canonicalWeilLatticeModel A F O K L hO r s).congruenceSubgroupAt n =
      (hω.canonicalWeilLatticeModel A F O K L hO (r + m) (s + m)).integralPoints := by
  ext g
  rw [hω.mem_integralPoints_canonicalWeilLatticeModel_iff A F O K L hO (r + m) (s + m) g]
  refine ((hω.latticeChart hO r s).mem_congruenceSubgroupAt_canonicalWeilModel_iff
    A F O K L n g).trans ?_
  rw [hJ, latticeChart_data, min_eq_left hs]
  exact hω.exists_fieldPoint_span_iff hO r s hs t m ht _

end Congruence

end IsRamifiedQuadraticValuation

end SU3Root

end Langlands.GroupScheme
