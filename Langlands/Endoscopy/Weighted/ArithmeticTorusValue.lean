import Langlands.Endoscopy.Weighted.ArithmeticTorusExplicit
import Mathlib.GroupTheory.Complement

/-! # Kottwitz value of the inertia-equivariant permutation point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace ArithmeticComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.MonoidalCategory TensorProduct WithZero
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Ngo.Counting Representation
open ClassFieldTheory.Local TorusPointsTensorGalois GaloisPoint IntegerNormalization

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem coset_equiv {J G : Type u} [Group J] [Group G] (ρ : J →* G)
    (hinj : Function.Injective ρ) : ∃ R : Set G, ∃ e : J × R ≃ G,
    ∀ j r, e (j, r) = ρ j * r.val := by
  let S : ρ.range.RightTransversal := default
  let f : J ≃ ρ.range := Equiv.ofBijective ρ.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hinj, ρ.rangeRestrict_surjective⟩
  exact ⟨S.val, (Equiv.prodCongr f (Equiv.refl S.val)).trans S.property.equiv.symm,
    fun _ _ => rfl⟩

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "K" => UnramifiedClosure F

/-- Adjoining the finite splitting field to the maximal unramified extension. -/
private theorem compositum_exists (E : IntermediateField F Ω) [FiniteDimensional F E]
    [IsGalois F E] : ∃ M : IntermediateField K Ω,
    FiniteDimensional K M ∧ IsGalois K M ∧ M.restrictScalars F = inertiaFixedField F ⊔ E := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F E
  have ha' : IntermediateField.adjoin F {(a : Ω)} = E := by
    have h := congrArg (fun N : IntermediateField F E => N.map E.val) ha
    change IntermediateField.adjoin F {E.val a} = E
    simpa only [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val] using h
  let M := IntermediateField.adjoin K {(a : Ω)}
  have hM : M.restrictScalars F = inertiaFixedField F ⊔ E := by
    change (IntermediateField.adjoin (inertiaFixedField F) {(a : Ω)}).restrictScalars F = _
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ha']
  let : Normal F M := by
    change Normal F (M.restrictScalars F)
    rw [hM]
    infer_instance
  let : Normal K M := Normal.tower_top_of_normal F K M
  exact ⟨M, IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := K) (a : Ω)), ⟨⟩, hM⟩

section Valuation
variable (M : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
  [FiniteDimensional (UnramifiedClosure F) M] [IsGalois (UnramifiedClosure F) M]

/-- Applying the unramified valuation to the field norm already gives the
integer normalization, by surjectivity of the norm over `K`. -/
private theorem valuation_norm (x : M) :
    MaximalUnramified.valuation F (Algebra.norm K x) = normalizedIntermediateValuation F M x := by
  let : Module.Free K M := Module.Free.of_divisionRing K M
  let f : M →*₀ ℤᵐ⁰ :=
    { toFun := fun y => MaximalUnramified.valuation F (Algebra.norm K y)
      map_zero' := by rw [Algebra.norm_zero, map_zero]
      map_one' := by rw [map_one, map_one]
      map_mul' := fun y z => by rw [map_mul, map_mul] }
  have hf : ∀ y z, f y ≤ f z ↔ intermediateValuation F M y ≤ intermediateValuation F M z := by
    intro y z
    change MaximalUnramified.valuation F _ ≤ MaximalUnramified.valuation F _ ↔ _
    rw [MaximalUnramified.valuation_isEquiv F _ _]
    change sepClosureValuation F (algebraMap K Ω (Algebra.norm K y)) ≤
      sepClosureValuation F (algebraMap K Ω (Algebra.norm K z)) ↔ _
    rw [intermediateValuation_norm, intermediateValuation_norm]
    exact pow_le_pow_iff_left₀ zero_le zero_le Module.finrank_pos.ne'
  have hu : IsNormalizedIntermediateValuation F M (valuationOfLeIff _ f hf) := by
    refine ⟨valuationOfLeIff_isEquiv _ _ _, fun a => ?_⟩
    obtain ⟨y, hy⟩ := MaximalUnramified.valuation_surjective F a
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [map_zero, ← hy, hy0, map_zero]⟩
    obtain ⟨z, hz⟩ := unramifiedClosure_hasDimensionLEOne F K M (Units.mk0 y hy0)
    have hz' : Algebra.norm K (z : M) = y := congrArg Units.val hz
    refine ⟨z, ?_⟩
    change MaximalUnramified.valuation F (Algebra.norm K (z : M)) = a
    rw [hz', hy]
  rw [← eq_normalizedIntermediateValuation F M hu]
  rfl

/-- The sum of the orders over a transversal is one. Its product has norm
of the same value as the ground field uniformizer. -/
private theorem sum_order_one {G : Type u} [Fintype G] {R : Type u} [Fintype R]
    (e : Gal(M/K) × R ≃ G) (s : R → G) (w : G → Mˣ)
    (hw : ∀ j r, (w (e (j, r)) : M) = j (w (s r) : M))
    (π : Fˣ) (hπ : normalizedUnitOrder F (.ofMul π) = 1)
    (hv : sepClosureValuation F (algebraMap M Ω ((∏ g, w g : Mˣ) : M)) =
      sepClosureValuation F (algebraMap F Ω (π : F))) :
    ∑ r, (IntegerValuation.orderUnits (normalizedIntermediateValuation F M) (w (s r))).toAdd = 1 := by
  let a := ∏ r, w (s r)
  have hprod : ((∏ g, w g : Mˣ) : M) = algebraMap K M (Algebra.norm K (a : M)) := by
    rw [Algebra.norm_eq_prod_automorphisms, Units.coe_prod, ← Equiv.prod_comp e,
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [a, Units.coe_prod, map_prod, hw]
  rw [hprod, ← IsScalarTower.algebraMap_apply K M Ω,
    IsScalarTower.algebraMap_apply F K Ω (π : F)] at hv
  have hc : MaximalUnramified.valuation F (Algebra.norm K (a : M)) =
      MaximalUnramified.valuation F (algebraMap F K (π : F)) :=
    (MaximalUnramified.valuation_isEquiv F).eq_iff.mpr hv
  have ha : (IntegerValuation.orderUnits (normalizedIntermediateValuation F M) a).toAdd = 1 := by
    rw [IntegerValuation.orderUnits_toAdd, ← valuation_norm, hc, MaximalUnramified.valuation_base]
    exact hπ
  simpa only [a, map_prod, toAdd_prod] using ha

end Valuation

section Inertia
variable (E : IntermediateField F (SeparableClosure F)) [IsGalois F E]
  (M : IntermediateField (UnramifiedClosure F) (SeparableClosure F))

private def inertiaLift (j : Gal(M/K)) : separableInertia F := by
  refine ⟨(j.liftNormal Ω).restrictScalars F, ?_⟩
  rw [← fixingSubgroup_inertiaFixedField, IntermediateField.mem_fixingSubgroup_iff]
  exact fun a ha => (j.liftNormal Ω).commutes (⟨a, ha⟩ : K)

private theorem inertiaLift_apply (j : Gal(M/K)) (a : M) :
    (inertiaLift F M j).val (algebraMap M Ω a) = algebraMap M Ω (j a) :=
  j.liftNormal_commutes Ω a

/-- Restricting the inertia lifts gives a free action on the splitting group. -/
private theorem inertia_cosets (hM : M.restrictScalars F = inertiaFixedField F ⊔ E) :
    ∃ R : Set Gal(E/F), ∃ e : Gal(M/K) × R ≃ Gal(E/F),
    ∀ j r, e (j, r) = (inertiaLift F M j).val.restrictNormal E * r.val := by
  have hEM : E ≤ M.restrictScalars F := hM ▸ le_sup_right
  let ρ : Gal(M/K) →* Gal(E/F) := MonoidHom.mk'
    (fun j => (inertiaLift F M j).val.restrictNormal E) (by
      intro j j'
      apply AlgEquiv.ext
      intro a
      apply (algebraMap E Ω).injective
      rw [AlgEquiv.mul_apply, AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes,
        AlgEquiv.restrictNormal_commutes]
      let b : M := ⟨a, hEM a.property⟩
      change (inertiaLift F M (j * j')).val (algebraMap M Ω b) =
        (inertiaLift F M j).val ((inertiaLift F M j').val (algebraMap M Ω b))
      rw [inertiaLift_apply, inertiaLift_apply, inertiaLift_apply, AlgEquiv.mul_apply])
  have hinj : Function.Injective ρ := by
    apply (injective_iff_map_eq_one ρ).mpr
    intro j hj
    have hfix : (inertiaLift F M j).val ∈ (M.restrictScalars F).fixingSubgroup := by
      rw [hM, IntermediateField.fixingSubgroup_sup, fixingSubgroup_inertiaFixedField]
      refine ⟨(inertiaLift F M j).property, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_⟩
      intro a ha
      change (inertiaLift F M j).val.restrictNormal E = 1 at hj
      change (inertiaLift F M j).val (algebraMap E Ω (⟨a, ha⟩ : E)) = _
      rw [← AlgEquiv.restrictNormal_commutes, hj]
      rfl
    apply AlgEquiv.ext
    intro a
    apply (algebraMap M Ω).injective
    rw [← inertiaLift_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix a a.property
  exact coset_equiv ρ hinj

end Inertia

section Norm
variable (M : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
  [FiniteDimensional (UnramifiedClosure F) M] [IsGalois (UnramifiedClosure F) M]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]

/-- A point given by a sum of pure tensors on a free permutation set is
obtained by applying the relative norm to the sum over a transversal. -/
private theorem norm_expansion {G : Type u} [Fintype G] {R : Type u} [Fintype R]
    (e : Gal(M/K) × R ≃ G) (s : R → G) (w : G → Mˣ)
    (ν : G → cocharacterLattice (baseChanged F M T))
    (hw : ∀ j r, (w (e (j, r)) : M) = j (w (s r) : M))
    (hν : ∀ j r, ν (e (j, r)) =
      cocharacterLattice.galoisRepresentation F M T (j.restrictScalars F) (ν (s r))) :
    relativeExtend F K M T.toGrp (relativeNorm F K M T (coefficientEvaluation F M T
      (∑ r, Additive.ofMul (w (s r)) ⊗ₜ[ULift.{u} ℤ] ν (s r))).toMul) =
    (coefficientEvaluation F M T (∑ g, Additive.ofMul (w g) ⊗ₜ[ULift.{u} ℤ] ν g)).toMul := by
  let z := fun g => Additive.ofMul (w g) ⊗ₜ[ULift.{u} ℤ] ν g
  have h (j : Gal(M/K)) : relativeConjugate F K M T.toGrp j
      (coefficientEvaluation F M T (∑ r, z (s r))).toMul =
      (coefficientEvaluation F M T (∑ r, z (e (j, r)))).toMul := by
    have hsum : TensorProduct.map (unitsGaloisLinear F M (j.restrictScalars F))
        ((cocharacterLattice.galoisRepresentation F M T (j.restrictScalars F)).restrictScalars
          (ULift.{u} ℤ)) (∑ r, z (s r)) = ∑ r, z (e (j, r)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hu : w (e (j, r)) = Units.map j.toMonoidHom (w (s r)) := Units.ext (hw j r)
      simp only [z, TensorProduct.map_tmul, hν, hu]
      rfl
    rw [← hsum, coefficientEvaluation_map_galois, toMul_ofMul]
    rfl
  rw [relativeExtend_norm, Finset.prod_congr rfl fun j _ => h j, ← toMul_sum, ← map_sum,
    ← Equiv.sum_comp e, Fintype.sum_prod_type]

end Norm

open InducedCocharacterBasis

section Geometric
variable (E : IntermediateField F (SeparableClosure F))
  (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffine T.X.left] in
/-- Geometrically extended conjugates give the same class in coinvariants. -/
private theorem orbit_class (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (x : cocharacterLattice (baseChanged F E T)) (g : Gal(E/F)) :
    Coinvariants.mk (torusAction F Ω T) (extendGeometricCocharacters F E Ω T
      (cocharacterLattice.galoisRepresentation F E T g x)) =
    Coinvariants.mk (torusAction F Ω T) (cocharacterLattice.towerExtension F E Ω T x) := by
  rw [extend_eq_tower, cocharacterLattice.towerExtension_galois F E Ω T hE g
    (g.liftNormal Ω) (fun a => g.liftNormal_commutes Ω a)]
  exact Coinvariants.mk_self_apply (torusAction F Ω T) _ _

/-- Extension of the cocharacter through a splitting stage in the closure. -/
private theorem extend_orbit (A : Type u) [Field A] [Algebra F A] [Algebra E A] [Algebra A Ω]
    [IsScalarTower F E A] [IsScalarTower F A Ω] [IsScalarTower E A Ω]
    (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (x : cocharacterLattice (baseChanged F E T)) :
    extendGeometricCocharacters F A Ω T (extendGeometricCocharacters F E A T x) =
      extendGeometricCocharacters F E Ω T x :=
  extendGeometricCocharacters_extend F E A Ω T
    (hE.baseChange_fieldTower F E Ω T.toGrp) (not_isOfFinOrder_uniformizer F E) x

end Geometric

section Evaluation
set_option synthInstance.maxHeartbeats 120000
variable (E : IntermediateField F (SeparableClosure F)) [IsGalois F E] [Fintype Gal(E/F)]
    (M : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
    [Algebra E M] [IsScalarTower F E M] [IsScalarTower E M (SeparableClosure F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]

omit [Fintype Gal(E/F)] [IsAffine T.X.left] in
/-- Restrict an inertia lift to the cocharacter's splitting field, or act
on its extension over the compositum. -/
private theorem inertia_orbit (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (x : cocharacterLattice (baseChanged F E T)) (j : Gal(M/K)) (g : Gal(E/F)) :
    extendGeometricCocharacters F E M T (cocharacterLattice.galoisRepresentation F E T
      ((inertiaLift F M j).val.restrictNormal E * g) x) =
    cocharacterLattice.galoisRepresentation F M T (j.restrictScalars F)
      (extendGeometricCocharacters F E M T (cocharacterLattice.galoisRepresentation F E T g x)) := by
  rw [map_mul, Module.End.mul_apply, extend_eq_tower, extend_eq_tower]
  refine cocharacterLattice.towerExtension_galois F E M T hE _ _ ?_ _
  intro a
  apply (algebraMap M Ω).injective
  rw [AlgEquiv.restrictScalars_apply, ← inertiaLift_apply, ← IsScalarTower.algebraMap_apply E M Ω,
    ← IsScalarTower.algebraMap_apply E M Ω, AlgEquiv.restrictNormal_commutes]

variable [FiniteDimensional (UnramifiedClosure F) M] [IsGalois (UnramifiedClosure F) M]

/-- Compute the Kottwitz value of an inertia-equivariant permutation point
over `M` by the norm law and then pass to full coinvariants. -/
private theorem norm_class (hT : IsTorus T.toGrp) (hE : IsSplitTorus (baseChanged F E T).toGrp)
    (x : cocharacterLattice (baseChanged F E T)) {R : Type u} [Fintype R]
    (e : Gal(M/K) × R ≃ Gal(E/F)) (s : R → Gal(E/F))
    (he : ∀ j r, e (j, r) = (inertiaLift F M j).val.restrictNormal E * s r)
    (w : Gal(E/F) → Mˣ) (hw : ∀ j r, (w (e (j, r)) : M) = j (w (s r) : M))
    (hsum : ∑ r, (IntegerValuation.orderUnits (normalizedIntermediateValuation F M)
      (w (s r))).toAdd = 1) :
    ∃ t : torusKPoints F F T, relativeExtend F K M T.toGrp t =
      permutationPoint F E M T x (fun g => Additive.ofMul (w g)) ∧
      ∃ y, (torusKottwitz F F T hT t).toAdd = inertiaProjection F K Ω (torusAction F Ω T) y ∧
      Coinvariants.mk (torusAction F Ω T) y = Coinvariants.mk (torusAction F Ω T)
        (cocharacterLattice.towerExtension F E Ω T x) := by
  let ν := fun g => extendGeometricCocharacters F E M T
    (cocharacterLattice.galoisRepresentation F E T g x)
  let z := coefficientEvaluation F M T (∑ r, Additive.ofMul (w (s r)) ⊗ₜ[ULift.{u} ℤ] ν (s r))
  refine ⟨relativeNorm F K M T z.toMul, norm_expansion F M T e s w ν hw ?_,
    ∑ r, (IntegerValuation.orderUnits (normalizedIntermediateValuation F M) (w (s r))).toAdd •
      extendGeometricCocharacters F M Ω T (ν (s r)), ?_, ?_⟩
  · intro j r
    rw [he]
    exact inertia_orbit F E M T hE x j (s r)
  · have hM : IsSplitTorus (baseChanged F M T).toGrp := hE.baseChange_fieldTower F E M T.toGrp
    have hκ := (torusNormLawAt_iff F F T M hM _).mp
      ((torusKottwitzExistence F F T hT).2.1 M hM) z.toMul
    rw [hκ, toAdd_ofAdd, ofMul_toMul]
    exact normLawValue_sum F T M hM (fun r => w (s r)) (fun r => ν (s r))
  · simp only [map_sum, map_zsmul, ν, extend_orbit F E T M hE, orbit_class F E T hE]
    rw [← Finset.sum_smul, hsum, one_smul]

end Evaluation

/-- Coefficient extension for the permutation point. -/
private theorem extend_permutation (E : IntermediateField F Ω) [IsGalois F E] [Fintype Gal(E/F)]
    (A : Type u) [Field A] [Algebra F A] [Algebra E A] [Algebra A Ω]
    [IsScalarTower F E A] [IsScalarTower F A Ω] [IsScalarTower E A Ω]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (x : cocharacterLattice (baseChanged F E T))
    (c : Gal(E/F) → Additive Aˣ) :
    relativeExtend F A Ω T.toGrp (permutationPoint F E A T x c) =
      permutationPoint F E Ω T x (fun g => Additive.ofMul
        (Units.map (algebraMap A Ω).toMonoidHom (c g).toMul)) := by
  rw [permutationPoint, relativeExtend_coefficientEvaluation_sum, permutationPoint]
  simp only [extend_orbit F E T A hE]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3000000 in
/-- An inertia-equivariant family whose total product has uniformizer value
produces a point over the maximal unramified field. The class of its Kottwitz
value in full coinvariants is the given cocharacter with positive sign. -/
theorem frobenius_value (E L : IntermediateField F Ω) [FiniteDimensional F E] [IsGalois F E]
    [Fintype Gal(E/F)] [IsGalois F L] (hEL : E ≤ L) (hL : L ≤ inertiaFixedField F ⊔ E)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (x : cocharacterLattice (baseChanged F E T))
    (Q : Gal(E/F) → Additive Lˣ)
    (hQ : ∀ (i : separableInertia F) r, Q (i.val.restrictNormal E * r) =
      Additive.ofMul (Units.map (i.val.restrictNormal L).toMonoidHom (Q r).toMul))
    (π : Fˣ) (hπ : normalizedUnitOrder F (.ofMul π) = 1)
    (hv : sepClosureValuation F (algebraMap L Ω ((∏ r, (Q r).toMul : Lˣ) : L)) =
      sepClosureValuation F (algebraMap F Ω (π : F))) :
    letI : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
    letI : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ t : torusKPoints F F T,
      affinePointMap T.toGrp (CommAlgCat.ofHom (inertiaFixedField F).val) t =
        relativeExtend F L Ω T.toGrp (permutationPoint F E L T x Q) ∧
      ∃ y, (torusKottwitz F F T hT t).toAdd = inertiaProjection F K Ω (torusAction F Ω T) y ∧
      Coinvariants.mk (torusAction F Ω T) y = Coinvariants.mk (torusAction F Ω T)
        (cocharacterLattice.towerExtension F E Ω T x) := by
  classical
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  let : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsAffine T.X.left := torusIsAffine F T hT
  obtain ⟨M, hfin, hgal, hM⟩ := compositum_exists F E
  have hEM : E ≤ M.restrictScalars F := hM ▸ le_sup_right
  have hLM : L ≤ M.restrictScalars F := hM ▸ hL
  let : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  let : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower E M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨R, e, he⟩ := inertia_cosets F E M hM
  let : Fintype R := Fintype.ofFinite R
  let inclLM := inclusionHom F L M (fun _ ha => hLM ha)
  let w := fun g => Units.map inclLM (Q g).toMul
  have hw : ∀ j r, (w (e (j, r)) : M) = j (w r.val : M) := by
    intro j r
    apply (algebraMap M Ω).injective
    rw [← inertiaLift_apply, he]
    change algebraMap L Ω ((Q _).toMul : L) =
      (inertiaLift F M j).val (algebraMap L Ω ((Q r.val).toMul : L))
    rw [hQ]
    exact AlgEquiv.restrictNormal_commutes _ L _
  have hv' : sepClosureValuation F (algebraMap M Ω ((∏ r, w r : Mˣ) : M)) =
      sepClosureValuation F (algebraMap F Ω (π : F)) := by
    rw [show (∏ r, w r) = Units.map inclLM (∏ r, (Q r).toMul) from (map_prod _ _ _).symm]
    exact hv
  have hsum := sum_order_one F M e Subtype.val w hw π hπ hv'
  obtain ⟨t, ht, hy⟩ := norm_class F E M T hT hE x e Subtype.val he w hw hsum
  refine ⟨t, ?_, hy⟩
  change relativeExtend F K Ω T.toGrp t = _
  rw [← relativeExtend_relativeExtend F K M Ω, ht, extend_permutation F E M T hE,
    extend_permutation F E L T hE]
  rfl

end ArithmeticComparison
end Langlands.Endoscopy.Weighted
