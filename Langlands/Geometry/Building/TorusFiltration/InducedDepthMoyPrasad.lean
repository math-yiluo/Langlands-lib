import Langlands.Geometry.Building.TorusFiltration.InducedDepthPairs
import Langlands.BruhatTits.IntegralModels.InducedPrincipalUnits
import Langlands.BruhatTits.IntegralModels.WeilCongruenceLie

/-! # The Moy–Prasad quotient isomorphism of the induced depth models

For the multiplicative Weil restriction of a finite product `B = ∏ᵢ Eᵢ` of finite
separable extensions of the maximal unramified field `K` of a nonarchimedean local
field, this file gives Lie coordinates on the generic Lie algebra, identifies the
integral points and the Lie lattice of the depth-`r` model `depthModel F E r` with
the principal units and the ideal of the coefficient depth ideal `J_r`, and
transports `depthPrincipalUnitEquiv` to an isomorphism from the quotient of
integral-point groups to the quotient of Lie lattices. This is the induced-torus
computation in the proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*,
Proposition B.6.9. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalField
open Langlands.LocalGalois.Separable
open scoped NNReal TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.BruhatTits.IntegralModels.InducedTorusShallow

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "π" => baseUniformizer F

private local instance moyPrasadIntegersDVR : IsDiscreteValuationRing O :=
  fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
private local instance moyPrasadIntegersModule : Module O K :=
  @Algebra.toModule O K _ _ inferInstance

variable {I : Type u} [Fintype I]
  (E : I → IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [∀ i, FiniteDimensional (inertiaFixedField F) (E i)]

local notation "C" => productIntegers F E
local notation "B" => (∀ i, E i)
local notation "J" => depthIdeal F E

private local instance moyPrasadFieldAlgebra : ∀ i, Algebra K (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance moyPrasadFieldModule : ∀ i, Module K (E i) := fun i =>
  @Algebra.toModule _ _ _ _ (E i).toSubalgebra.algebra
private local instance moyPrasadFieldSMul : ∀ i, SMul K (E i) :=
  fun i => (E i).toSubalgebra.algebra.toSMul
private local instance moyPrasadAlgebra : Algebra K B := Pi.algebra _ _
private local instance moyPrasadModule : Module K B := @Algebra.toModule _ _ _ _
  (moyPrasadAlgebra F E)
private local instance moyPrasadSMul : SMul K B := (moyPrasadAlgebra F E).toSMul
private local instance moyPrasadFinite : Module.Finite K B := Module.Finite.pi
private local instance moyPrasadProjective : Module.Projective K B :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B)
private local instance moyPrasadTensorModule : Module K (K ⊗[O] C) :=
  TensorProduct.leftModule

local notation "W" => WeilGm.commGroupScheme (CommRingCat.of K) B

private local instance moyPrasadGenericLieModule : Module K (GenericLie O (W).toGrp) :=
  GenericLie.instModule O (W).toGrp

/-! ### Coefficients -/

omit [∀ i, FiniteDimensional K (E i)] in
private theorem coefficient_apply (z : C) (i : I) :
    productTensorEquiv F E (1 ⊗ₜ z) i = (z i : E i) := by
  rw [productTensorEquiv_tmul, map_one, one_mul]

omit [∀ i, FiniteDimensional K (E i)] in
private theorem coefficient_injective :
    Function.Injective (fun z : C => productTensorEquiv F E (1 ⊗ₜ z)) := by
  intro a b h
  funext i
  apply Subtype.ext
  have hi := congrFun h i
  simpa only [coefficient_apply] using hi

/-- The integral coefficient tuple `z ↦ (z_i)_i` as a ring homomorphism into the
generic coefficient algebra. -/
private def coefficientHom : C →+* B :=
  (productTensorEquiv F E).toAlgHom.toRingHom.comp
    (Algebra.TensorProduct.includeRight : C →ₐ[O] K ⊗[O] C).toRingHom

omit [∀ i, FiniteDimensional K (E i)] in
private theorem coefficientHom_apply (z : C) :
    coefficientHom F E z = productTensorEquiv F E (1 ⊗ₜ z) := rfl

omit [∀ i, FiniteDimensional K (E i)] in
/-- A generic tuple whose coordinates all have normalized value at least `r` is the
image of an element of the depth-`r` ideal. -/
private theorem exists_depthIdeal_of_coordinates {r : ℝ≥0} (b : B)
    (hb : ∀ i, ((r : ℝ) : WithTop ℝ) ≤ ν ((b i : E i) : Ω)) :
    ∃ j : C, j ∈ J r ∧ productTensorEquiv F E (1 ⊗ₜ j) = b := by
  let j : C := fun i => ⟨b i, (geometricValue_nonneg_iff F _).mp
    ((show (0 : WithTop ℝ) ≤ ((r : ℝ) : WithTop ℝ) by
      exact_mod_cast (show 0 ≤ r from zero_le)).trans (hb i))⟩
  refine ⟨j, (mem_depthIdeal F E r j).mpr hb, funext fun i => ?_⟩
  exact coefficient_apply F E j i

/-! ### Lie coordinates and the Lie lattice -/

/-- The coordinates of the generic Lie algebra of the multiplicative Weil
restriction of `∏ᵢ Eᵢ`: a tangent vector is the first-order coefficient of its
dual-number unit. -/
def depthLieCoordinates : GenericLie O (W).toGrp ≃ₗ[K] B :=
  (GenericLie.equiv O (W).toGrp).trans (WeilGm.lieCoefficientEquiv K B)

omit [Fintype I] [∀ i, FiniteDimensional K (E i)] in
private theorem uniformizer_pow_mem (r : ℝ≥0) :
    algebraMap O C (π ^ ⌈r⌉₊) ∈ J r := by
  rw [mem_depthIdeal]
  intro i
  change ((r : ℝ) : WithTop ℝ) ≤ ν ((((π : O) : K) : Ω) ^ ⌈r⌉₊)
  rw [AddValuation.map_pow, baseUniformizer_value, ← WithTop.coe_one, ← WithTop.coe_nsmul,
    WithTop.coe_le_coe, nsmul_one]
  exact_mod_cast Nat.le_ceil r

private theorem depthModel_eq (r : ℝ≥0) :
    depthModel F E r = WeilCongruence.integralModel O K (J r) B (productTensorEquiv F E)
      (π ^ ⌈r⌉₊) (pow_ne_zero _ (baseUniformizer_ne_zero F)) (uniformizer_pow_mem F E r) :=
  rfl

private theorem mem_depthModel_lieLattice_iff_exists (r : ℝ≥0) (Y : GenericLie O (W).toGrp) :
    Y ∈ (depthModel F E r).lieLattice ↔
      ∃ j : C, j ∈ J r ∧ depthLieCoordinates F E Y = productTensorEquiv F E (1 ⊗ₜ j) := by
  rw [depthModel_eq F E r]
  exact WeilCongruence.mem_lieLattice_iff O (J r) K B (productTensorEquiv F E) (π ^ ⌈r⌉₊)
    (pow_ne_zero _ (baseUniformizer_ne_zero F)) (uniformizer_pow_mem F E r) Y

/-- A generic tangent vector lies in the Lie lattice of the depth-`r` model exactly
when every coordinate has normalized additive value at least `r`. -/
theorem mem_depthModel_lieLattice_iff (r : ℝ≥0) (Y : GenericLie O (W).toGrp) :
    Y ∈ (depthModel F E r).lieLattice ↔
      ∀ i, ((r : ℝ) : WithTop ℝ) ≤ ν ((depthLieCoordinates F E Y i : E i) : Ω) := by
  rw [mem_depthModel_lieLattice_iff_exists]
  constructor
  · rintro ⟨j, hj, hY⟩ i
    rw [hY, coefficient_apply]
    exact (mem_depthIdeal F E r j).mp hj i
  · intro h
    obtain ⟨j, hj, hjY⟩ := exists_depthIdeal_of_coordinates F E _ h
    exact ⟨j, hj, hjY.symm⟩

/-! ### Integral points -/

/-- The rational point whose coefficient unit is the image of an integral unit. -/
private def unitPoint : Cˣ →* rationalPoints (W).toGrp :=
  (WeilGm.rationalUnitsEquiv K B).symm.toMonoidHom.comp
    (Units.map (coefficientHom F E).toMonoidHom)

private theorem unitPoint_val (w : Cˣ) :
    (WeilGm.rationalUnitsEquiv K B (unitPoint F E w) : B) =
      productTensorEquiv F E (1 ⊗ₜ (w : C)) := by
  change (WeilGm.rationalUnitsEquiv K B ((WeilGm.rationalUnitsEquiv K B).symm
    (Units.map (coefficientHom F E).toMonoidHom w)) : B) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

private theorem unitPoint_injective : Function.Injective (unitPoint F E) := by
  intro w w' h
  apply Units.ext
  apply coefficient_injective F E
  exact (unitPoint_val F E w).symm.trans
    ((congrArg (fun x => (WeilGm.rationalUnitsEquiv K B x : B)) h).trans (unitPoint_val F E w'))

private theorem unitPoint_mem (r : ℝ≥0) (w : Cˣ) :
    unitPoint F E w ∈ (depthModel F E r).integralPoints ↔ (w : C) - 1 ∈ J r := by
  rw [mem_depthModel]
  constructor
  · rintro ⟨w', hw', h⟩
    rw [unitPoint_val] at h
    have hw : w = w' := Units.ext (coefficient_injective F E h)
    rwa [hw]
  · intro hw
    exact ⟨w, hw, unitPoint_val F E w⟩

private theorem exists_unitPoint (r : ℝ≥0) (x : rationalPoints (W).toGrp)
    (hx : x ∈ (depthModel F E r).integralPoints) :
    ∃ w : Cˣ, (w : C) - 1 ∈ J r ∧ unitPoint F E w = x := by
  obtain ⟨w, hw, h⟩ := (mem_depthModel F E r x).mp hx
  refine ⟨w, hw, (WeilGm.rationalUnitsEquiv K B).injective (Units.ext ?_)⟩
  rw [unitPoint_val, h]

/-- The integral points of the depth-`r` model are the integral coefficient units
congruent to one modulo the depth-`r` ideal. -/
def depthModelPointEquiv (r : ℝ≥0) :
    WeilCongruence.principalUnits (J r) ≃* (depthModel F E r).integralPoints :=
  MulEquiv.ofBijective
    (((unitPoint F E).comp (WeilCongruence.principalUnits (J r)).subtype).codRestrict _
      fun w => (unitPoint_mem F E r w.val).mpr
        ((WeilCongruence.mem_principalUnits _ _).mp w.property))
    ⟨fun w w' h => Subtype.ext (unitPoint_injective F E (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨w, hw, h⟩ := exists_unitPoint F E r x.val x.property
        exact ⟨⟨w, (WeilCongruence.mem_principalUnits _ _).mpr hw⟩, Subtype.ext h⟩⟩

/-- The generic coefficients of the point attached to a principal unit are the
coordinates of that unit. -/
theorem depthModelPointEquiv_coordinate (r : ℝ≥0) (w : WeilCongruence.principalUnits (J r))
    (i : I) :
    (WeilGm.rationalUnitsEquiv K B (depthModelPointEquiv F E r w : rationalPoints (W).toGrp) :
      B) i = ((w : Cˣ) : C) i := by
  change (WeilGm.rationalUnitsEquiv K B (unitPoint F E w.val) : B) i = _
  rw [unitPoint_val, coefficient_apply]

/-! ### Lie lattices -/

private theorem map_one_tmul_smul {R k A V Y : Type*} [CommRing R] [Field k] [Algebra R k]
    [AddCommGroup A] [Module R A] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    (p : k ⊗[R] A →ₗ[k] V) (q : V →ₗ[k] Y) (c : R) (a : A) :
    q (p ((1 : k) ⊗ₜ[R] (c • a))) = (algebraMap R k c) • q (p ((1 : k) ⊗ₜ[R] a)) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← q.map_smul, ← p.map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The generic tangent vector whose coordinates are those of an element of the
depth ideal. -/
private def idealLie (r : ℝ≥0) : J r →ₗ[O] GenericLie O (W).toGrp where
  toFun j := (depthLieCoordinates F E).symm (productTensorEquiv F E (1 ⊗ₜ (j : C)))
  map_add' j j' := by
    rw [Submodule.coe_add, TensorProduct.tmul_add, map_add, map_add]
  map_smul' c j := map_one_tmul_smul (productTensorEquiv F E).toAlgHom.toLinearMap
    (depthLieCoordinates F E).symm.toLinearMap c (j : C)

private theorem depthLieCoordinates_idealLie (r : ℝ≥0) (j : J r) :
    depthLieCoordinates F E (idealLie F E r j) = productTensorEquiv F E (1 ⊗ₜ (j : C)) :=
  (depthLieCoordinates F E).apply_symm_apply _

private theorem idealLie_mem (r s : ℝ≥0) (j : J r) :
    idealLie F E r j ∈ (depthModel F E s).lieLattice ↔ (j : C) ∈ J s := by
  rw [mem_depthModel_lieLattice_iff, depthLieCoordinates_idealLie, mem_depthIdeal]
  simp only [coefficient_apply]

/-- The depth-`r` ideal is the Lie lattice of the depth-`r` model, through the Lie
coordinates. -/
def depthModelLieEquiv (r : ℝ≥0) : J r ≃ₗ[O] (depthModel F E r).lieLattice :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (depthModel F E r).lieLattice (idealLie F E r)
      fun j => (idealLie_mem F E r r j).mpr j.property)
    ⟨fun j j' h => Subtype.ext (coefficient_injective F E
        ((depthLieCoordinates_idealLie F E r j).symm.trans
          ((congrArg (fun Y : (depthModel F E r).lieLattice =>
            depthLieCoordinates F E (Y : GenericLie O (W).toGrp)) h).trans
            (depthLieCoordinates_idealLie F E r j')))),
      fun Y => by
        obtain ⟨j, hj, hY⟩ := (mem_depthModel_lieLattice_iff_exists F E r Y.val).mp Y.property
        refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
        apply (depthLieCoordinates F E).injective
        rw [LinearMap.codRestrict_apply, depthLieCoordinates_idealLie, hY]⟩

/-- The Lie coordinates of the tangent vector attached to an element of the depth
ideal are the coordinates of that element. -/
theorem depthModelLieEquiv_coordinate (r : ℝ≥0) (j : J r) (i : I) :
    depthLieCoordinates F E (depthModelLieEquiv F E r j : GenericLie O (W).toGrp) i =
      ((j : C) i : E i) := by
  change depthLieCoordinates F E (idealLie F E r j) i = _
  rw [depthLieCoordinates_idealLie, coefficient_apply]

/-! ### The quotient isomorphism -/

/-- The element of the depth-`r` Lie lattice whose coordinates are the
coefficients of an integral point minus one. -/
def depthModelDifference (r : ℝ≥0) (x : (depthModel F E r).integralPoints) :
    (depthModel F E r).lieLattice :=
  depthModelLieEquiv F E r ⟨(((depthModelPointEquiv F E r).symm x : Cˣ) : C) - 1,
    (WeilCongruence.mem_principalUnits _ _).mp ((depthModelPointEquiv F E r).symm x).property⟩

/-- The tangent coefficients of `depthModelDifference` are the coefficients of the
point minus one. -/
theorem depthModelDifference_coordinate (r : ℝ≥0) (x : (depthModel F E r).integralPoints) :
    depthLieCoordinates F E (depthModelDifference F E r x : GenericLie O (W).toGrp) =
      (WeilGm.rationalUnitsEquiv K B (x : rationalPoints (W).toGrp) : B) - 1 := by
  let w := (depthModelPointEquiv F E r).symm x
  let j : J r := ⟨((w : Cˣ) : C) - 1, (WeilCongruence.mem_principalUnits _ _).mp w.property⟩
  funext i
  refine (depthModelLieEquiv_coordinate F E r j i).trans ?_
  exact congrArg (fun z : E i => z - 1) ((depthModelPointEquiv_coordinate F E r w i).symm.trans
    (congrArg (fun y : (depthModel F E r).integralPoints =>
      (WeilGm.rationalUnitsEquiv K B (y : rationalPoints (W).toGrp) : B) i)
      ((depthModelPointEquiv F E r).apply_symm_apply x)))

private theorem rationalPoints_mul_comm (x y : rationalPoints (W).toGrp) : x * y = y * x :=
  (WeilGm.rationalUnitsEquiv K B).injective (by rw [map_mul, map_mul, mul_comm])

/-- The integral points of the depth-`s` model that lie in the integral-point group
of the depth-`r` model form a normal subgroup of that group, since the rational
points of the torus commute. -/
instance depthModel_integralPoints_subgroupOf_normal (r s : ℝ≥0) :
    ((depthModel F E s).integralPoints.subgroupOf (depthModel F E r).integralPoints).Normal :=
  ⟨fun n hn g => by
    have hg : g * n * g⁻¹ = n := Subtype.ext
      ((congrArg (· * (g : rationalPoints (W).toGrp)⁻¹)
        (rationalPoints_mul_comm F E (g : rationalPoints (W).toGrp) n)).trans
        (mul_inv_cancel_right _ _))
    rwa [hg]⟩

private theorem pointDenominator (r s : ℝ≥0) :
    ((depthModel F E s).integralPoints.subgroupOf (depthModel F E r).integralPoints).map
        (depthModelPointEquiv F E r).symm.toMonoidHom =
      (WeilCongruence.principalUnits (J s)).subgroupOf (WeilCongruence.principalUnits (J r)) := by
  ext w
  refine (Subgroup.mem_map_equiv (f := (depthModelPointEquiv F E r).symm)).trans ?_
  rw [MulEquiv.symm_symm, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    WeilCongruence.mem_principalUnits]
  exact unitPoint_mem F E s w.val

private theorem map_eq_of_mem_equiv {R X Y : Type*} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) (P : Submodule R X) (Q : Submodule R Y)
    (h : ∀ x, x ∈ P ↔ e x ∈ Q) : P.map e.toLinearMap = Q := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact h x

private theorem lieDenominator (r s : ℝ≥0) :
    ((Submodule.comap (Submodule.subtype (J r)) (J s)).restrictScalars O).map
        (depthModelLieEquiv F E r : J r →ₗ[O] (depthModel F E r).lieLattice) =
      (depthModel F E s).lieLattice.comap (depthModel F E r).lieLattice.subtype := by
  exact map_eq_of_mem_equiv (depthModelLieEquiv F E r) _ _ fun j => (idealLie_mem F E r s j).symm

/-- The Moy–Prasad isomorphism of the induced depth models for `0 < r` and
`s ≤ 2r`: the quotient of the integral points of the depth-`r` model by their
intersection with the integral points of the depth-`s` model is isomorphic to the
quotient of the Lie lattice of the depth-`r` model by its intersection with the Lie
lattice of the depth-`s` model. When also `r ≤ s`, the depth-`s` integral points and
Lie lattice lie in the depth-`r` ones, so the denominators are the depth-`s` objects
themselves. -/
def depthModelMoyPrasadEquiv (r s : ℝ≥0) (hr : 0 < r) (hs : s ≤ 2 * r) :
    ((depthModel F E r).integralPoints ⧸
        (depthModel F E s).integralPoints.subgroupOf (depthModel F E r).integralPoints) ≃*
      Multiplicative ((depthModel F E r).lieLattice ⧸
        (depthModel F E s).lieLattice.comap (depthModel F E r).lieLattice.subtype) :=
  ((QuotientGroup.congr _ _ (depthModelPointEquiv F E r).symm (pointDenominator F E r s)).trans
      (depthPrincipalUnitEquiv F E r s hr hs)).trans
    (AddEquiv.toMultiplicative
      ((Submodule.Quotient.restrictScalarsEquiv O
          (Submodule.comap (Submodule.subtype (J r)) (J s))).symm.trans
        (Submodule.Quotient.equiv _ _ (depthModelLieEquiv F E r)
          (lieDenominator F E r s))).toAddEquiv)

/-- On a representative, the Moy–Prasad isomorphism is the class of the tangent
vector whose coordinates are the coefficients of the point minus one. -/
@[simp] theorem depthModelMoyPrasadEquiv_mk (r s : ℝ≥0) (hr : 0 < r) (hs : s ≤ 2 * r)
    (x : (depthModel F E r).integralPoints) :
    depthModelMoyPrasadEquiv F E r s hr hs (QuotientGroup.mk x) =
      Multiplicative.ofAdd (Submodule.Quotient.mk (depthModelDifference F E r x)) :=
  rfl

end Langlands.BruhatTits.IntegralModels.InducedTorusShallow
