import Langlands.Geometry.Building.TorusFiltration.InducedDepthPairs
import Langlands.Geometry.Building.TorusFiltration.Construction
import Langlands.Geometry.Building.KPInducedTorusIwahoriProof
import Langlands.GroupScheme.IntegralModel.CharacterValuationBound
import Langlands.Geometry.Building.UnramifiedStabilizerDescent

/-! # The first congruence shift of the induced standard filtration -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalField
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

section Transport

variable {A k : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
  [Field k] [Algebra A k] [IsFractionRing A k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} (N : IntegralModel A k G) (d : G ≅ H)

private def modelWithGenericIso : IntegralModel A k H :=
  { N with genericIso := N.genericIso ≪≫ d }

omit [IsLocalRing A] in
private def modelWithGenericIso_iso : N.Iso (modelWithGenericIso N d) d where
  iso := Iso.refl _
  generic_comm := by simp [modelWithGenericIso]

omit [IsLocalRing A] in
private theorem modelWithGenericIso_integralPoints :
    (modelWithGenericIso N d).integralPoints = N.integralPoints.map (rationalPoints.map d.hom) :=
  (modelWithGenericIso_iso N d).map_integralPoints.symm

omit [IsLocalRing A] in
/-- The transported integral points are detected by the inverse map on rational points. -/
private theorem mem_modelWithGenericIso_integralPoints (x : rationalPoints H) :
    x ∈ (modelWithGenericIso N d).integralPoints ↔
      rationalPoints.map d.inv x ∈ N.integralPoints := by
  rw [modelWithGenericIso_integralPoints]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have roundTrip : rationalPoints.map d.inv (rationalPoints.map d.hom y) = y := by
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
        d.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
    rw [roundTrip]
    exact hy
  · intro hx
    exact ⟨rationalPoints.map d.inv x, hx, by
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
        d.inv_hom_id, Grp.id_hom_hom, Category.comp_id]⟩

private theorem modelWithGenericIso_congruenceSubgroup :
    (modelWithGenericIso N d).congruenceSubgroup =
      N.congruenceSubgroup.map (rationalPoints.map d.hom) := by
  have h (x : N.integralSections) := (modelWithGenericIso_iso N d).integralPointMap_naturality x
  have hp (x : N.integralSections) :
      (modelWithGenericIso N d).integralPointMap x = rationalPoints.map d.hom (N.integralPointMap x) := by
    have hx := h x
    change (modelWithGenericIso N d).integralPointMap (rationalPoints.map (𝟙 N.group) x) = _ at hx
    rwa [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] at hx
  change N.congruenceKernel.map (modelWithGenericIso N d).integralPointMap =
    (N.congruenceKernel.map N.integralPointMap).map (rationalPoints.map d.hom)
  rw [Subgroup.map_map, show (modelWithGenericIso N d).integralPointMap =
    (rationalPoints.map d.hom).comp N.integralPointMap from MonoidHom.ext hp]

end Transport

section Coefficients

variable {k B B' : Type u} [Field k] [CommRing B] [Algebra k B] [Module.Finite k B]
  [Module.Projective k B] [CommRing B'] [Algebra k B'] [Module.Finite k B'] [Module.Projective k B']

private theorem rationalUnitsEquiv_congrIso (e : B ≃ₐ[k] B')
    (x : rationalPoints (WeilGm.groupScheme (CommRingCat.of k) B)) :
    (WeilGm.rationalUnitsEquiv k B'
      (rationalPoints.map (WeilGm.congrIso e).hom x) : B') =
      e (WeilGm.rationalUnitsEquiv k B x : B) := by
  let A := CommRingCat.of k
  let T := Over.mk (𝟙 (Spec A))
  rw [WeilGm.rationalUnitsEquiv_eq_sectionUnitsEquiv, WeilGm.rationalUnitsEquiv_eq_sectionUnitsEquiv]
  change WeilGm.sectionTensorEquiv A B'
    (WeilGm.pointsEquiv A B' T (x ≫ (WeilGm.congrIso e).hom.hom.hom)) =
      e (WeilGm.sectionTensorEquiv A B (WeilGm.pointsEquiv A B T x))
  rw [WeilGm.congrIso_hom_points, WeilGm.tensorUnitsEquiv_val]
  suffices h : ∀ z : B ⊗[A] ((algΓ A).obj T).unop,
      WeilGm.sectionTensorEquiv A B' (Algebra.TensorProduct.congr e AlgEquiv.refl z) =
        e (WeilGm.sectionTensorEquiv A B z) by
    exact h _
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    rw [WeilGm.sectionTensorEquiv_tmul A B b a]
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.refl_toAlgHom, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      WeilGm.sectionTensorEquiv_tmul]
    exact (e.toLinearEquiv.map_smul ((Scheme.ΓSpecIso A).hom a : k) b).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end Coefficients

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

open InducedTorusShallow

/-- The standard positive terms on an induced torus are its geometric-character terms. -/
theorem localTorusFiltration_eq_geometric_of_induced
    (R : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine R.X.left]
    (hR : IsInducedTorus R) {r : ℝ≥0} (hr : 0 < r) :
    localTorusFiltration F R hR.isTorus r = localGeometricCharacterCongruence F R r := by
  let S := localTorusSplittingData F R hR.isTorus
  rw [localTorusFiltration_eq_of_splitting F S.L R hR.isTorus S.splits]
  exact localTorusFiltrationAtSplitting_eq_geometric_of_induced F S.L R S.splits hR hr

private theorem characterCongruence_map_iso
    {W R : CommGroupScheme (Spec (CommRingCat.of K))} (d : W.toGrp ≅ R.toGrp) (r : ℝ≥0) :
    (localGeometricCharacterCongruence F W r).map (rationalPoints.map d.hom) =
      localGeometricCharacterCongruence F R r := by
  apply le_antisymm (map_extendedCharacterCongruence_le K Ω ν W.toGrp d.hom r)
  intro x hx
  have h := map_extendedCharacterCongruence_le K Ω ν R.toGrp d.inv r ⟨x, hx, rfl⟩
  refine ⟨rationalPoints.map d.inv x, h, ?_⟩
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, d.inv_hom_id,
    Grp.id_hom_hom, Category.comp_id]

/-- The inclusion into the separable closure does not change the valuation of a
    coordinate when an intermediate field is presented inside the splitting field. -/
private theorem intermediateValuation_equivMap
    (L : IntermediateField K Ω) (E : IntermediateField K L) (x : E) :
    intermediateValuation F (E.map (IsScalarTower.toAlgHom K L Ω))
      (E.equivMap (IsScalarTower.toAlgHom K L Ω) x) =
        intermediateValuation F L (algebraMap E L x) := rfl

section CoefficientModel

variable {L : IntermediateField (inertiaFixedField F) (SeparableClosure F)}
  [FiniteDimensional (inertiaFixedField F) L] [IsGalois (inertiaFixedField F) L]
  {I : Type u} [Fintype I] [DecidableEq I] (E : I → IntermediateField (inertiaFixedField F) L)

local notation "LtoOmega" => IsScalarTower.toAlgHom K L Ω
/-- The splitting-field factors mapped into the separable closure. -/
private abbrev mappedFields : I → IntermediateField K Ω := fun i => (E i).map LtoOmega

local notation "D" => mappedFields F E
local notation "B₁" => (∀ i, E i)
local notation "B₂" => (∀ i : I, D i)

private local instance splittingFactorAlgebra : ∀ i, Algebra K (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance splittingFactorModule : ∀ i, Module K (E i) :=
  fun i => @Algebra.toModule _ _ _ _ (E i).toSubalgebra.algebra
private local instance splittingFactorSMul : ∀ i, SMul K (E i) :=
  fun i => (E i).toSubalgebra.algebra.toSMul
private local instance splittingFactorFinite : ∀ i, FiniteDimensional K (E i) :=
  fun i => IntermediateField.finiteDimensional_left (E i)
private local instance splittingProductAlgebra : Algebra K B₁ := Pi.algebra _ _
private local instance splittingProductModule : Module K B₁ := Algebra.toModule
private local instance splittingProductFinite : Module.Finite K B₁ := Module.Finite.pi
private local instance splittingProductProjective : Module.Projective K B₁ :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B₁)

private local instance mappedFactorAlgebra : ∀ i : I, Algebra K (D i) :=
  fun i => (D i).toSubalgebra.algebra
private local instance mappedFactorModule : ∀ i : I, Module K (D i) :=
  fun i => @Algebra.toModule _ _ _ _ (D i).toSubalgebra.algebra
private local instance mappedFactorSMul : ∀ i : I, SMul K (D i) :=
  fun i => (D i).toSubalgebra.algebra.toSMul
private local instance mappedFactorFinite : ∀ i : I, FiniteDimensional K (D i) :=
  fun i => Module.Finite.equiv ((E i).equivMap LtoOmega).toLinearEquiv
private local instance mappedProductAlgebra : Algebra K B₂ := Pi.algebra _ _
private local instance mappedProductModule : Module K B₂ := Algebra.toModule
private local instance mappedProductFinite : Module.Finite K B₂ := Module.Finite.pi
private local instance mappedProductProjective : Module.Projective K B₂ :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B₂)

local notation "W₁" => WeilGm.commGroupScheme (CommRingCat.of K) B₁
local notation "W₂" => WeilGm.commGroupScheme (CommRingCat.of K) B₂

private def coefficientEquiv : B₁ ≃ₐ[K] B₂ :=
  AlgEquiv.piCongrRight (fun i => (E i).equivMap LtoOmega)

private def mappedDepthModel (s : ℝ≥0) : IntegralModel O K (W₂).toGrp := by
  have model := depthModel F D s
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact model

omit [IsGalois (inertiaFixedField F) L] [DecidableEq I] in
private theorem mappedDepthModel_zero_of_coordinates (z : rationalPoints (W₂).toGrp)
    (hz : ∀ i, intermediateValuation F (D i) ((WeilGm.rationalUnitsEquiv K B₂ z).val i) = 1) :
    z ∈ (mappedDepthModel F E 0).integralPoints := by
  have member := @mem_depthModel_zero_of_coordinate_valuation F
    ‹Field F› ‹ValuativeRel F› ‹TopologicalSpace F› ‹IsNonarchimedeanLocalField F› I
    ‹Fintype I› D (fun i => inferInstance)
  dsimp only [mappedDepthModel, id]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact member z hz

omit [IsGalois (inertiaFixedField F) L] [DecidableEq I] in
private theorem mappedDepthModel_integralPoints_positive (s : ℝ≥0) (hs : 0 < s) :
    (mappedDepthModel F E s).integralPoints = localGeometricCharacterCongruence F W₂ s := by
  have positive := depthModel_integralPoints_positive F D s hs
  dsimp only [mappedDepthModel, id]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact positive

omit [IsGalois (inertiaFixedField F) L] [DecidableEq I] in
private theorem mappedDepthModel_congruenceSubgroup (s : ℝ≥0) :
    (mappedDepthModel F E s).congruenceSubgroup = (mappedDepthModel F E (s + 1)).integralPoints := by
  have step := depthModel_congruenceSubgroup F D s
  dsimp only [mappedDepthModel, id]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact step

omit [IsGalois (inertiaFixedField F) L] [DecidableEq I] in
private theorem mappedDepthModel_smooth (s : ℝ≥0) : (mappedDepthModel F E s).IsSmooth := by
  have smooth := depthModel_smooth F D s
  dsimp only [mappedDepthModel, id]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact smooth

/-- A point in the character kernel gives a depth-zero integral point after
    mapping each splitting-field coefficient into the separable closure. -/
private theorem map_mem_depthModel_zero_of_characterValuationKernel
    (y : rationalPoints (W₁).toGrp)
    (hy : y ∈ characterValuationKernel (fixedFieldValuation F) (W₁).toGrp) :
    rationalPoints.map (WeilGm.congrIso (coefficientEquiv F E)).hom y ∈
      (mappedDepthModel F E 0).integralPoints := by
  let eB := coefficientEquiv F E
  let z : rationalPoints (W₂).toGrp := rationalPoints.map (WeilGm.congrIso eB).hom y
  have unitValuation (i : I) :
      intermediateValuation F (D i) ((WeilGm.rationalUnitsEquiv K B₂ z).val i) = 1 := by
    let w : E i := (WeilGm.rationalUnitsEquiv K B₁ y).val i
    have hv := WeilGm.product_coordinate_valuation_eq_one_of_mem K L E
      (fixedFieldValuation F) (intermediateValuation F L)
      (intermediateValuation_conjugate F L) y hy i
    dsimp only [MulEquiv.piUnits, MulEquiv.coe_mk, Equiv.coe_fn_mk] at hv
    have hcoord := congrFun (rationalUnitsEquiv_congrIso eB y) i
    change (WeilGm.rationalUnitsEquiv K B₂ z).val i = (E i).equivMap LtoOmega w at hcoord
    have hmap := intermediateValuation_equivMap F L (E i) w
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        exact (congrArg (intermediateValuation F (D i)) hcoord).trans (hmap.trans hv)
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact mappedDepthModel_zero_of_coordinates F E z unitValuation

/-- A product presentation over an embedded splitting field gives smooth
    models realizing both the standard term and its first congruence. -/
private theorem exists_inducedStandardModel_of_weilProduct
    (R : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine R.X.left]
    (hR : IsInducedTorus R) (hL : IsSplitTorus (GaloisPointComparison.baseChanged K L R.toGrp))
    (e : R ≅ W₁) (r : ℝ≥0) :
    ∃ N : IntegralModel O K R.toGrp, N.IsSmooth ∧
      N.integralPoints = localTorusFiltration F R hR.isTorus r ∧
      N.congruenceSubgroup = localTorusFiltration F R hR.isTorus (r + 1) := by
  let eB := coefficientEquiv F E
  let e' : R ≅ W₂ := e ≪≫ WeilGm.commCongrIso eB
  let d : (W₂).toGrp ≅ R.toGrp :=
    { hom := CommGroupScheme.groupHom e'.inv
      inv := CommGroupScheme.groupHom e'.hom
      hom_inv_id := congrArg CommGroupScheme.groupHom e'.inv_hom_id
      inv_hom_id := congrArg CommGroupScheme.groupHom e'.hom_inv_id }
  let P (s : ℝ≥0) := mappedDepthModel F E s
  let N (s : ℝ≥0) := modelWithGenericIso (P s) d
  have hzero : (N 0).integralPoints = localTorusFiltration F R hR.isTorus 0 := by
    rw [localTorusFiltration_zero F L R hR.isTorus hL, inducedTorusIwahori F R L hL hR]
    apply le_antisymm
    · rw [← characterValuationKernel_eq_of_isEquiv (MaximalUnramified.valuation_isEquiv F)]
      exact (N 0).integralPoints_le_characterValuationKernel fun a =>
        ((MaximalUnramified.valuation_isEquiv F).le_one_iff_le_one).mpr a.property
    · intro x hx
      let y : rationalPoints (W₁).toGrp := rationalPoints.map (CommGroupScheme.groupHom e.hom) x
      have hy : y ∈ characterValuationKernel (fixedFieldValuation F) (W₁).toGrp :=
        map_characterValuationKernel_le (fixedFieldValuation F)
          (CommGroupScheme.groupHom e.hom) ⟨x, hx, rfl⟩
      let z : rationalPoints (W₂).toGrp := rationalPoints.map (WeilGm.congrIso eB).hom y
      have hz : z ∈ (P 0).integralPoints :=
        map_mem_depthModel_zero_of_characterValuationKernel F E y hy
      have hzi : z = rationalPoints.map d.inv x := by
        change (x ≫ (CommGroupScheme.groupHom e.hom).hom.hom) ≫
          (CommGroupScheme.groupHom (WeilGm.commCongrIso eB).hom).hom.hom =
            x ≫ (CommGroupScheme.groupHom (e.hom ≫ (WeilGm.commCongrIso eB).hom)).hom.hom
        rw [comp_groupHom_comp]
      have hz' : rationalPoints.map d.inv x ∈ (P 0).integralPoints :=
        Eq.mp (congrArg (fun t : rationalPoints (W₂).toGrp => t ∈ (P 0).integralPoints) hzi) hz
      have transported := (mem_modelWithGenericIso_integralPoints (P 0) d x).mpr hz'
      set_option backward.isDefEq.respectTransparency true in
        with_reducible_and_instances exact transported
  have hpoints (s : ℝ≥0) : (N s).integralPoints = localTorusFiltration F R hR.isTorus s := by
    by_cases hs : s = 0
    · subst s
      exact hzero
    · have hs' := pos_of_ne_zero hs
      have transport := modelWithGenericIso_integralPoints (P s) d
      have positive := mappedDepthModel_integralPoints_positive F E s hs'
      have mapped := congrArg (fun U : Subgroup (rationalPoints (W₂).toGrp) =>
        U.map (rationalPoints.map d.hom)) positive
      have geometric := characterCongruence_map_iso F d s
      have standard := localTorusFiltration_eq_geometric_of_induced F R hR hs'
      set_option backward.isDefEq.respectTransparency true in
        with_reducible_and_instances exact transport.trans (mapped.trans (geometric.trans standard.symm))
  have shift : (N r).congruenceSubgroup = (N (r + 1)).integralPoints := by
    have transport := modelWithGenericIso_congruenceSubgroup (P r) d
    have step := mappedDepthModel_congruenceSubgroup F E r
    have mapped := congrArg (fun U : Subgroup (rationalPoints (W₂).toGrp) =>
      U.map (rationalPoints.map d.hom)) step
    have transported := modelWithGenericIso_integralPoints (P (r + 1)) d
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact transport.trans (mapped.trans transported.symm)
  have smooth : (N r).IsSmooth := by
    change (P r).IsSmooth
    exact mappedDepthModel_smooth F E r
  exact ⟨N r, smooth, hpoints r, shift.trans (hpoints (r + 1))⟩

end CoefficientModel

private theorem exists_inducedStandardModel
    (R : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine R.X.left]
    (hR : IsInducedTorus R) (r : ℝ≥0) :
    ∃ N : IntegralModel O K R.toGrp, N.IsSmooth ∧
      N.integralPoints = localTorusFiltration F R hR.isTorus r ∧
      N.congruenceSubgroup = localTorusFiltration F R hR.isTorus (r + 1) := by
  classical
  let S := localTorusSplittingData F R hR.isTorus
  obtain ⟨n, E, ⟨e⟩⟩ := inducedTorusWeilDecomposition K S.L R S.splits hR
  let I := ULift.{u} (Fin n)
  let q : I ≃ Fin n := Equiv.ulift
  let E' (i : I) : IntermediateField K S.L := E (q i)
  let : ∀ i, Algebra K (E i) := fun i => (E i).toSubalgebra.algebra
  let : ∀ i, Module K (E i) := fun i => @Algebra.toModule _ _ _ _ (E i).toSubalgebra.algebra
  let : ∀ i, SMul K (E i) := fun i => (E i).toSubalgebra.algebra.toSMul
  let : ∀ i, Algebra K (E' i) := fun i => (E' i).toSubalgebra.algebra
  let : ∀ i, Module K (E' i) := fun i => @Algebra.toModule _ _ _ _ (E' i).toSubalgebra.algebra
  let : ∀ i, SMul K (E' i) := fun i => (E' i).toSubalgebra.algebra.toSMul
  let B₀ := ∀ i, E i
  let B₁ := ∀ i, E' i
  let A₀ : Algebra K B₀ := Pi.algebra _ _
  let A₁ : Algebra K B₁ := Pi.algebra _ _
  let : Module K B₀ := @Algebra.toModule _ _ _ _ A₀
  let : Module K B₁ := @Algebra.toModule _ _ _ _ A₁
  let : SMul K B₀ := A₀.toSMul
  let : SMul K B₁ := A₁.toSMul
  let : ∀ i, FiniteDimensional K (E i) := fun i => IntermediateField.finiteDimensional_left (E i)
  let : ∀ i, FiniteDimensional K (E' i) := fun i => IntermediateField.finiteDimensional_left (E' i)
  let : Module.Finite K B₀ := Module.Finite.pi
  let : Module.Finite K B₁ := Module.Finite.pi
  let : Module.Projective K B₀ := Module.Projective.of_basis (Module.Basis.ofVectorSpace K B₀)
  let : Module.Projective K B₁ := Module.Projective.of_basis (Module.Basis.ofVectorSpace K B₁)
  let : Algebra K (∀ i : I, E (q i)) := A₁
  let reindex : B₀ ≃ₐ[K] B₁ := (AlgEquiv.piCongrLeft K (fun i : Fin n => E i) q).symm
  let W₁ := WeilGm.commGroupScheme (CommRingCat.of K) B₁
  let e₁ : R ≅ W₁ := e ≪≫ WeilGm.commCongrIso reindex
  exact exists_inducedStandardModel_of_weilProduct F E' R hR S.splits e₁ r

private theorem congruenceSubgroup_le_of_integralPoints_le
    {R : CommGroupScheme (Spec (CommRingCat.of K))} {M N : IntegralModel O K R.toGrp}
    (hM : M.IsSmooth) (h : M.integralPoints ≤ N.integralPoints) :
    M.congruenceSubgroup ≤ N.congruenceSubgroup := by
  have hp : M.integralPoints.map (rationalPoints.map (𝟙 R.toGrp)) ≤ N.integralPoints := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using h hx
  obtain ⟨f⟩ := exists_hom_of_map_integralPoints_le IntegralModel.smoothHomExtension F hM rfl hp
  rw [← M.congruenceSubgroupAt_one, ← N.congruenceSubgroupAt_one]
  intro x hx
  simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using
    f.map_mem_congruenceSubgroupAt 1 hx

/-- For a smooth model of an induced standard term, reduction to the identity
cuts out the next term one unit deeper. -/
theorem inducedStandardCongruence
    (R : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine R.X.left] (hR : IsInducedTorus R)
    (r : ℝ≥0) (M : IntegralModel O K R.toGrp)
    (hM : M.IsSmooth) (h : M.integralPoints = localTorusFiltration F R hR.isTorus r) :
    M.congruenceSubgroup = localTorusFiltration F R hR.isTorus (r + 1) := by
  obtain ⟨N, hN, hpoints, hshift⟩ := exists_inducedStandardModel F R hR r
  have heq := h.trans hpoints.symm
  exact (le_antisymm (congruenceSubgroup_le_of_integralPoints_le F hM heq.le)
    (congruenceSubgroup_le_of_integralPoints_le F hN heq.ge)).trans hshift

end Local

end Langlands.Geometry.Building
