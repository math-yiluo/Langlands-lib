import Langlands.Geometry.Building.MultipliableRootChartLie
import Langlands.Geometry.Building.RootModelUnramifiedLattice
import Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModelExistence
import Langlands.Geometry.Building.RootGroupLinearizationProof
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation
import Langlands.GroupScheme.IntegralModel.GenericCoordinateDenominator

/-! # Charts of multipliable roots with adapted integral points

This module proves that every chart of a multipliable relative root `a` built from weight
coordinates has adapted integral points (`HasAdaptedIntegralPoints`), given the description of
the depth-zero fixer of a lifted apartment point in a relative root group over `K = F^ur`
(`UnramifiedRootFiberOneStabilizerStatement`).

For an affine root `ψ` with derivative `a` the integral points `R` of the root model `𝒰_ψ`
over the integers `𝒪` of `K` are, in chart coordinates over `K`,
* a subgroup stable under the scalings `(x, w) ↦ (u x, u² w)` by units `u` of `𝒪`, the
  conjugations by the points `ν(u)` of the coroot of `2a`;
* such that a point with vanishing vector chart coordinate (a point of `U_{2a}(K)`) lies in `R`
  if and only if its central chart coordinate lies in the coordinate lattice of the depth-zero
  fixer in `U_{2a}(K)` (`exists_oneStabilizer_coordinateLattice`);
* with vector coordinates forming a lattice.
The quadratic normal form of such subgroups (`exists_adaptedChart_of_subgroup`) then gives the
adapted chart data.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance adaptedChartAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).obj H).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap F (UnramifiedClosure F)))
  infer_instance

private instance unramifiedRootAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffineHom (baseChanged F (inertiaFixedField F) H).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd H.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

private instance unramifiedRootAffine {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffine (baseChanged F (inertiaFixedField F) H).X.left :=
  isAffine_of_isAffineHom (baseChanged F (inertiaFixedField F) H).X.hom

/-- A value at least `r` exceeds `r` by a nonnegative amount. -/
private theorem withTop_zero_le_add_neg {v : WithTop ℝ} {r : ℝ} (h : (r : WithTop ℝ) ≤ v) :
    ((0 : ℝ) : WithTop ℝ) ≤ v + ((-r : ℝ) : WithTop ℝ) := by
  induction v using WithTop.recTopCoe with
  | top => simp
  | coe q =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    have := WithTop.coe_le_coe.mp h
    linarith

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

set_option maxHeartbeats 4000000 in
/-- **The depth-zero fixer in a relative root group without higher multiples in weight
coordinates.** For a relative root `b` without higher multiples and a point `z` of the
apartment, the points of `U_b(K)` fixing the lift of `z` in `G(K)^1` are, in the weight
coordinates of `U_b` extended to `K`, the `𝒪`-combinations of the columns of an invertible
matrix. -/
theorem exists_oneStabilizer_coordinateLattice
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u}) (β : relativeRoots P.i)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i β.1) (z : P.Apartment) :
    ∃ B : (Matrix (Fin (P.rootGroupWeightCoordinates β hhigh).1)
      (Fin (P.rootGroupWeightCoordinates β hhigh).1) (inertiaFixedField F))ˣ,
    ∀ w : rationalPoints (baseChanged F (UnramifiedClosure F) (P.rootGroupScheme β)),
      rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
          (P.rootGroupInclusion β)) w ∈
        P.unramifiedApartmentLift.2.buildingData.oneStabilizer
          (P.unramifiedApartmentLift.2.buildingData.apartmentMap
            (P.unramifiedApartmentLift.2.e z)) ↔
      ∃ c : Fin (P.rootGroupWeightCoordinates β hhigh).1 → fixedFieldIntegers F,
        RelativeRoot.rationalCoordinateVector
            (RelativeRoot.vectorBaseChangeCoordinates
              (P.rootGroupWeightCoordinates β hhigh).2.1 (inertiaFixedField F)) w =
          (B : Matrix _ _ (inertiaFixedField F)) *ᵥ
            (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) ∘ c) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  let t := P.unramifiedApartmentLift.1
  let L := P.unramifiedApartmentLift.2
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  have hGK : IsConnectedReductive (baseChanged F (UnramifiedClosure F) G) :=
    connectedReductiveFieldExtensionStatement F (UnramifiedClosure F) G P.isConnectedReductive
  have : Smooth (baseChanged F (UnramifiedClosure F) G).X.hom := hGK.smooth
  have haK := ((mem_roots_baseChange_iff (K := UnramifiedClosure F) G P.S hS P.i β).mpr β.2).1
  obtain ⟨B, hB⟩ := exists_rootFiber_coordinateLattice hGK (MaximalUnramified.isQuasiSplit F hGK)
    t.upstairsInclusion t.isMaximalSplitTorus
    (hS.baseChange (algebraBaseMap F (UnramifiedClosure F)))
    ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t.f)
    (UnramifiedComparisonTorus.ApartmentLift.fieldFactorization (t := t)) haK
    (hhigh.baseChange (K := UnramifiedClosure F) hS P.i)
    (RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F) P.i
      β.1 (P.rootGroupInclusion_isRepresentedBy _))
    ((P.rootGroupWeightCoordinates β hhigh).2.2.rootBaseChange
      (K := UnramifiedClosure F) P.i β.1 (P.rootGroupInclusion_isRepresentedBy _))
    (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
    (MaximalUnramified.valuationSubring_isHenselian F) L.apartment L.centralizer
    L.isOmegaCompatible (L.e z)
  refine ⟨B, fun w => ?_⟩
  have hspan := hfix F G P t L z β _ _ (P.rootGroupInclusion_isRepresentedBy β)
  have hiff : rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion β)) w ∈
      L.buildingData.oneStabilizer (L.buildingData.apartmentMap (L.e z)) ↔
      rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion β)) w ∈ L.buildingData.rootFiltrationSpan (L.e z) (L.rootFiber β) 0 := by
    rw [← hspan, Subgroup.mem_inf]
    exact ⟨fun h => ⟨⟨w, rfl⟩, h⟩, fun h => h.2⟩
  refine hiff.trans ((hB w).trans ⟨fun ⟨c, hc⟩ => ⟨fun j => ⟨(c j : inertiaFixedField F),
    (MaximalUnramified.mem_valuationSubring_iff F _).1 (c j).2⟩, hc⟩,
    fun ⟨c, hc⟩ => ⟨fun j => ⟨(c j : inertiaFixedField F),
    (MaximalUnramified.mem_valuationSubring_iff F _).2 (c j).2⟩, hc⟩⟩)

/-- Points of the split torus over `K` with all character values of valuation one lie in the
one-stabilizer of every lifted apartment point. -/
theorem map_mem_oneStabilizer_of_mem_characterValuationKernel
    (t : rationalPoints ((CommGroupScheme.baseChange
      (algebraBaseMap F (UnramifiedClosure F))).obj P.S).toGrp)
    (ht : t ∈ characterValuationKernel (MaximalUnramified.valuation F)
      ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).obj P.S).toGrp)
    (y : P.Apartment) :
    rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map P.i)
        t ∈
      P.unramifiedApartmentLift.2.buildingData.oneStabilizer
        (P.unramifiedApartmentLift.2.buildingData.apartmentMap (P.unramifiedApartmentLift.2.e y)) := by
  let tc := P.unramifiedApartmentLift.1
  let L := P.unramifiedApartmentLift.2
  let φ := CommGroupScheme.groupHom
      ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map tc.f) ≫
    L.centralizer.s
  have hz := IntegerValuation.map_mem_characterValuationKernel (MaximalUnramified.valuation F) φ ht
  have h := L.buildingData.map_mem_oneStabilizer hz (L.e y)
  have heq : rationalPoints.map L.buildingData.centralizer.j (rationalPoints.map φ t) =
      rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map
        P.i) t := by
    rw [← UnramifiedComparisonTorus.ApartmentLift.fieldFactorization (t := tc)]
    simp only [rationalPoints.map_apply, φ, Grp.comp_hom_hom, Category.assoc]
    rw [← Grp.comp_hom_hom, L.centralizer.comp_eq]
  rw [heq] at h
  exact h

/-- Units of the integers of `F^ur` have valuation one. -/
theorem valuation_algebraMap_unit (u : (fixedFieldIntegers F)ˣ) :
    MaximalUnramified.valuation F (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) u) =
      1 := by
  have h1 : MaximalUnramified.valuation F
      (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) u) ≤ 1 :=
    (MaximalUnramified.mem_valuationSubring_iff F _).2 (u : fixedFieldIntegers F).2
  have h2 : MaximalUnramified.valuation F
      (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) ↑u⁻¹) ≤ 1 :=
    (MaximalUnramified.mem_valuationSubring_iff F _).2 ((u⁻¹ : (fixedFieldIntegers F)ˣ) :
      fixedFieldIntegers F).2
  have hmul : MaximalUnramified.valuation F
      (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) u) *
      MaximalUnramified.valuation F
        (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) ↑u⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  by_contra hne
  have hlt := lt_of_le_of_ne h1 hne
  have := mul_lt_one_of_lt_of_le hlt h2
  rw [hmul] at this
  exact lt_irrefl _ this

theorem matrixVec_transpose {R' : Type*} [CommRing R'] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R') (x : Fin n → R') :
    VectorBilinearCoordinate.matrixVec (fun i j => Bᵀ i j) x = B *ᵥ x := by
  funext l
  simp only [VectorBilinearCoordinate.matrixVec, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The transpose of an invertible matrix. -/
def transposeUnit {R' : Type*} [CommRing R'] {n : ℕ} (B : (Matrix (Fin n) (Fin n) R')ˣ) :
    (Matrix (Fin n) (Fin n) R')ˣ :=
  ⟨(B : Matrix (Fin n) (Fin n) R')ᵀ, ((B⁻¹ : (Matrix (Fin n) (Fin n) R')ˣ) :
      Matrix (Fin n) (Fin n) R')ᵀ,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

@[simp] theorem transposeUnit_val {R' : Type*} [CommRing R'] {n : ℕ}
    (B : (Matrix (Fin n) (Fin n) R')ˣ) :
    (transposeUnit B : Matrix (Fin n) (Fin n) R') = (B : Matrix (Fin n) (Fin n) R')ᵀ := rfl

section Scaling

variable (hU : AffineRootGroupModelStatement.{u}) {hP : P.SatisfiesApartmentAxioms}
  (ψ : P.affineRoots) {h2a : 2 • (P.affineRootDerivative ψ).1 ∈ relativeRoots P.i}
  (N : RelativeRoot.HeisenbergNormalForm (P.rootQuotientDatum hP (P.affineRootDerivative ψ) h2a))
  {d : ℕ} {e : ∀ T : Over (Spec (CommRingCat.of F)),
    (T ⟶ (P.rootQuotientDatum hP (P.affineRootDerivative ψ) h2a).V.X) ≃*
      Multiplicative (Fin d → Γ(T.left, ⊤))}
  (heW : RelativeRoot.IsWeightVectorCoordinates
    (P.rootQuotientDatum hP (P.affineRootDerivative ψ) h2a).action (P.affineRootDerivative ψ).1 e)
  (hb : RelativeRoot.IsBilinearVectorPairing e
    (P.doubleRootCoordinates hP (P.affineRootDerivative ψ) h2a).2.1 N.cocycle)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
include heW hb in
/-- **Unit scalings of the integral points of a multipliable root model.** The integral points
of `𝒰_ψ` over the integers of `F^ur` are stable under the scalings `(x, w) ↦ (u x, u² w)` of
chart coordinates by units `u`: these are the conjugations by the points `ν(u)` of the coroot of
`2a`, which fix every lifted apartment point. -/
theorem exists_scaled_mem_integralPoints (u : (fixedFieldIntegers F)ˣ)
    {g : rationalPoints (baseChanged F (inertiaFixedField F)
      (P.rootGroupScheme (P.affineRootDerivative ψ)))}
    (hg : g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints) :
    ∃ g' ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints,
      RelativeRoot.HeisenbergNormalForm.chartVec heW.1
          (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g' =
        algebraMap (fixedFieldIntegers F) (inertiaFixedField F) u •
          RelativeRoot.HeisenbergNormalForm.chartVec heW.1
            (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g ∧
      RelativeRoot.HeisenbergNormalForm.chartCenter heW.1
          (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g' =
        algebraMap (fixedFieldIntegers F) (inertiaFixedField F) u ^ 2 •
          RelativeRoot.HeisenbergNormalForm.chartCenter heW.1
            (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  let ν := P.hasOppositeFactorPairs.rootCoroot P.i hS ⟨2 • (P.affineRootDerivative ψ).1, h2a⟩
  have hν : latticePairing P.S (P.affineRootDerivative ψ).1 ν = 1 := by
    have h := P.hasOppositeFactorPairs.rootCoroot_pairing P.i hS
      ⟨2 • (P.affineRootDerivative ψ).1, h2a⟩
    change latticePairing P.S (2 • (P.affineRootDerivative ψ).1) ν = 2 at h
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h
    push_cast at h
    omega
  let c : (inertiaFixedField F)ˣ :=
    Units.map (algebraMap (fixedFieldIntegers F) (inertiaFixedField F)).toMonoidHom u
  have hc : MaximalUnramified.valuation F (c : inertiaFixedField F) = 1 :=
    valuation_algebraMap_unit u
  obtain ⟨t, ht, -, hΨ⟩ := exists_unitCocharacterPoint (k := F) (K := inertiaFixedField F)
    (G := G) P.i ν (MaximalUnramified.valuation F) hc
  let s := (((Gm.affinePointsEquiv _).symm c :
      Lie.AffinePoints (Gm (Spec (CommRingCat.of F))).toGrp (inertiaFixedField F)) ≫
    (CommGroupScheme.groupHom ν).hom.hom)
  have hs : (Lie.characterValue (P.affineRootDerivative ψ).1 s : inertiaFixedField F) =
      algebraMap (fixedFieldIntegers F) (inertiaFixedField F) u := by
    rw [characterValue_unitCocharacterPoint, hν, zpow_one]
    rfl
  let g' := (baseChangeCoeffEquiv F (inertiaFixedField F)
      (P.rootGroupScheme (P.affineRootDerivative ψ))).symm
    ((RelativeRoot.subgroupAction P.i (P.affineRootDerivative ψ).1
      (P.rootGroupInclusion (P.affineRootDerivative ψ))
      (P.rootGroupInclusion_isRepresentedBy (P.affineRootDerivative ψ))).act s
        (baseChangeCoeffEquiv F (inertiaFixedField F)
          (P.rootGroupScheme (P.affineRootDerivative ψ)) g))
  obtain ⟨hv, hcen⟩ := RelativeRoot.HeisenbergNormalForm.chart_act_baseChangeCoeff heW.1
    (P.doubleRootCoordinates hP _ h2a).2.2.1 hb (inertiaFixedField F) heW
    (P.doubleRootCoordinates hP _ h2a).2.2 s g
  refine ⟨g', ?_, by rw [hv, hs], by rw [hcen, hs]⟩
  -- membership of the conjugate
  obtain ⟨z, hz⟩ := P.exists_affineRoot_eq_zero ψ
  have hmodel := P.affineRootModel_baseChangeUnramified_map hU hP ψ P.unramifiedApartmentLift.1
    P.unramifiedApartmentLift.2 z hz
  have hinj : Function.Injective (rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map (P.rootGroupInclusion (P.affineRootDerivative ψ)))) := by
    have : Mono ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ))).hom.hom :=
      (RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F) P.i
        (P.affineRootDerivative ψ).1 (P.rootGroupInclusion_isRepresentedBy _)).1
    intro x y h
    exact (cancel_mono _).mp h
  have hgS : rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
      (P.rootGroupInclusion (P.affineRootDerivative ψ))) g ∈ P.unramifiedApartmentLift.2.buildingData.oneStabilizer
        (P.unramifiedApartmentLift.2.buildingData.apartmentMap
          (P.unramifiedApartmentLift.2.e z)) := by
    have h := Subgroup.mem_map_of_mem (rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ)))) hg
    rw [hmodel] at h
    exact h.2
  have htS := P.map_mem_oneStabilizer_of_mem_characterValuationKernel t ht z
  have hkey : rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
      (P.rootGroupInclusion (P.affineRootDerivative ψ))) g' =
      rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map
        P.i) t *
      rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ))) g *
      (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map
        P.i) t)⁻¹ := by
    have hΨ' : baseChangeCoeffEquiv F (inertiaFixedField F) G
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map
          P.i) t) = s ≫ P.i.hom.hom := by
      rw [hΨ, Category.assoc]
    apply (baseChangeCoeffEquiv F (inertiaFixedField F) G).injective
    rw [map_mul, map_mul, map_inv, hΨ', baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_map,
      affinePointsTarget_apply, affinePointsTarget_apply, MulEquiv.apply_symm_apply,
      RelativeRoot.subgroupAction_act_comp]
  have hg'S : rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
      (P.rootGroupInclusion (P.affineRootDerivative ψ))) g' ∈ P.unramifiedApartmentLift.2.buildingData.oneStabilizer
        (P.unramifiedApartmentLift.2.buildingData.apartmentMap
          (P.unramifiedApartmentLift.2.e z)) := by
    rw [hkey]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ htS hgS) (Subgroup.inv_mem _ htS)
  have hmem : rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
      (P.rootGroupInclusion (P.affineRootDerivative ψ))) g' ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints.map
        (rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
          (P.rootGroupInclusion (P.affineRootDerivative ψ)))) := by
    rw [hmodel]
    exact ⟨⟨g', rfl⟩, hg'S⟩
  obtain ⟨g'', hg'', heq⟩ := hmem
  rwa [hinj heq] at hg''

set_option synthInstance.maxHeartbeats 400000 in
include heW hb in
/-- **A common denominator of the vector chart coordinates of integral points.** The vector
chart coordinates are regular functions on `U_K`, so they have a common denominator on the
integral points of the model. -/
theorem exists_chartVec_denominator :
    ∃ b : fixedFieldIntegers F, b ≠ 0 ∧
      ∀ g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints, ∀ l : Fin d,
        algebraMap (fixedFieldIntegers F) (inertiaFixedField F) b *
            RelativeRoot.HeisenbergNormalForm.chartVec heW.1
              (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g l ∈
          Set.range (algebraMap (fixedFieldIntegers F) (inertiaFixedField F)) := by
  have key : ∀ l : Fin d, ∃ b : fixedFieldIntegers F, b ≠ 0 ∧
      ∀ g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints,
        algebraMap (fixedFieldIntegers F) (inertiaFixedField F) b *
            RelativeRoot.HeisenbergNormalForm.chartVec heW.1
              (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g l ∈
          Set.range (algebraMap (fixedFieldIntegers F) (inertiaFixedField F)) := by
    intro l
    obtain ⟨f, hf⟩ := RelativeRoot.HeisenbergNormalForm.exists_chartVec_eq_evaluation heW.1
      (P.doubleRootCoordinates hP _ h2a).2.2.1 hb (inertiaFixedField F) l
    obtain ⟨b, hb0, hB⟩ :=
      (P.affineRootModel hU hP ψ).baseChangeUnramified.exists_mul_evaluation_mem_range f
    exact ⟨b, hb0, fun g hg => by rw [hf g]; exact hB g hg⟩
  choose b hb0 hB using key
  refine ⟨∏ l, b l, Finset.prod_ne_zero_iff.mpr fun l _ => hb0 l, fun g hg l => ?_⟩
  obtain ⟨r, hr⟩ := hB l g hg
  refine ⟨(∏ l' ∈ Finset.univ.erase l, b l') * r, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ l)]
  simp only [map_mul]
  rw [hr]
  ring

set_option maxHeartbeats 4000000 in
include heW hb in
/-- **Scaled rational points in the integral points of a multipliable root model.** Every
vector of `F^d` has a nonzero multiple which is the vector chart coordinate of an integral point
of `𝒰_ψ`. Let `g` be a point of `U_a(F)` with the given vector chart coordinates, `ν` the
coroot of `2a` and `c` a suitable power of the uniformizer. The conjugate `ν(c)⁻¹ g ν(c)` lies
in the affine root group `U_ψ`, and its vector chart coordinates are those of `g` scaled by
`c⁻¹`. -/
theorem exists_mem_integralPoints_ratVec_smul (x : Fin d → F) :
    ∃ c : Fˣ, ∃ h ∈ (P.affineRootModel hU hP ψ).integralPoints,
      RelativeRoot.HeisenbergNormalForm.ratVec heW.1
          (P.doubleRootCoordinates hP _ h2a).2.2.1 hb h = (c : F) • x := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨g₀, hg₀, -⟩ := RelativeRoot.HeisenbergNormalForm.exists_ratVec_ratCenter heW.1
    (P.doubleRootCoordinates hP _ h2a).2.2.1 hb x 0
  obtain ⟨z, hz⟩ := P.exists_affineRoot_eq_zero ψ
  have hu : rationalPoints.map (P.rootGroupInclusion (P.affineRootDerivative ψ)) g₀ ∈
      rootGroupPoints P.i (P.affineRootDerivative ψ).1 :=
    (P.mem_rootGroupPoints_iff_exists _ _).2 ⟨g₀, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ((n : ℝ) : WithTop ℝ) ≤ z.val (P.affineRootDerivative ψ).1
      (rationalPoints.map (P.rootGroupInclusion (P.affineRootDerivative ψ)) g₀) := by
    induction z.val (P.affineRootDerivative ψ).1
      (rationalPoints.map (P.rootGroupInclusion (P.affineRootDerivative ψ)) g₀)
      using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe q => exact ⟨⌊q⌋, WithTop.coe_le_coe.mpr (Int.floor_le q)⟩
  let ν := P.hasOppositeFactorPairs.rootCoroot P.i hS ⟨2 • (P.affineRootDerivative ψ).1, h2a⟩
  have hν : latticePairing P.S (P.affineRootDerivative ψ).1 ν = 1 := by
    have h := P.hasOppositeFactorPairs.rootCoroot_pairing P.i hS
      ⟨2 • (P.affineRootDerivative ψ).1, h2a⟩
    change latticePairing P.S (2 • (P.affineRootDerivative ψ).1) ν = 2 at h
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h
    push_cast at h
    omega
  let c : Fˣ := SplitTorusValuation.uniformizerUnit F ^ n
  have hc : localFieldOrder F c = n := by
    simp [c, localFieldOrder, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]
  let s := CocharacterUniformizer.cocharacterPoints F P.S ν c
  have hs : rationalCharacterEval ((rationalCharacters.equivCharacterLattice P.S).symm
      (P.affineRootDerivative ψ).1) s = c := by
    rw [CocharacterUniformizer.rationalCharacterEval_cocharacterPoints, hν, zpow_one]
  let g₁ := (RelativeRoot.subgroupAction P.i (P.affineRootDerivative ψ).1
      (P.rootGroupInclusion (P.affineRootDerivative ψ))
      (P.rootGroupInclusion_isRepresentedBy (P.affineRootDerivative ψ))).act s⁻¹ g₀
  have hconj : rationalPoints.map (P.rootGroupInclusion (P.affineRootDerivative ψ)) g₁ =
      (rationalPoints.map P.i s)⁻¹ *
        rationalPoints.map (P.rootGroupInclusion (P.affineRootDerivative ψ)) g₀ *
        rationalPoints.map P.i s := by
    rw [rationalPoints.map_apply, RelativeRoot.subgroupAction_act_comp,
      ← rationalPoints.map_apply, ← rationalPoints.map_apply, map_inv, inv_inv]
  have hmem : rationalPoints.map (P.rootGroupInclusion (P.affineRootDerivative ψ)) g₁ ∈
      P.affineRootGroup (P.affineRootDerivative ψ) ψ.1 := by
    refine (KPApartmentData.mem_affineRootGroup_iff (P.affineRootDerivative_spec ψ) z).2
      ⟨(P.mem_rootGroupPoints_iff_exists _ _).2 ⟨g₁, rfl⟩, ?_⟩
    rw [hz, hconj, z.isSplitTorusCompatible _ (P.affineRootDerivative ψ).2 s _ hu, hs, hc]
    exact withTop_zero_le_add_neg hn
  rw [← P.affineRootModel_integralPoints hU hP ψ] at hmem
  obtain ⟨h, hh, heq⟩ := hmem
  have hhg : h = g₁ := P.rationalPoints_map_rootGroupInclusion_injective _ heq
  refine ⟨c⁻¹, h, hh, ?_⟩
  rw [hhg, RelativeRoot.HeisenbergNormalForm.ratVec_act heW.1
    (P.doubleRootCoordinates hP _ h2a).2.2.1 hb heW (P.doubleRootCoordinates hP _ h2a).2.2,
    map_inv, hs, hg₀]

include heW hb in
/-- **Scaled points over `F^ur` in the integral points of a multipliable root model.** Every
vector of `F^d` has a nonzero multiple which is the vector chart coordinate of an integral point
of `𝒰_ψ` over the integers of `F^ur`. -/
theorem exists_chartVec_eq_smul (x : Fin d → F) :
    ∃ c : Fˣ, ∃ g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints,
      RelativeRoot.HeisenbergNormalForm.chartVec heW.1
          (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g =
        fun l => algebraMap F (inertiaFixedField F) ((c : F) * x l) := by
  obtain ⟨c, h, hh, hv⟩ := P.exists_mem_integralPoints_ratVec_smul hU ψ N heW hb x
  refine ⟨c, GaloisPointComparison.rationalExtend F (inertiaFixedField F) _ h,
    ((P.affineRootModel hU hP ψ).mem_integralPoints_rationalExtend_iff_unramified h).2 hh, ?_⟩
  rw [RelativeRoot.HeisenbergNormalForm.chartVec_rationalExtend, hv]
  rfl

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
include heW hb in
/-- **The vector chart coordinates of the integral points of a multipliable root model form a
lattice.** They form an `𝒪`-submodule of `K^d` by the unit scalings, which is finitely
generated by the common denominator and spans `K^d` by the scaled rational points. -/
theorem exists_vec_lattice :
    ∃ BV : (Matrix (Fin d) (Fin d) (inertiaFixedField F))ˣ,
      (∀ g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints,
        ∃ a : Fin d → fixedFieldIntegers F,
          RelativeRoot.HeisenbergNormalForm.chartVec heW.1
              (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g =
            VectorBilinearCoordinate.matrixVec
              (fun i j => (BV : Matrix (Fin d) (Fin d) (inertiaFixedField F)) i j)
              (fun i => algebraMap (fixedFieldIntegers F) (inertiaFixedField F) (a i))) ∧
      ∀ a : Fin d → fixedFieldIntegers F,
        ∃ g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints,
          RelativeRoot.HeisenbergNormalForm.chartVec heW.1
              (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g =
            VectorBilinearCoordinate.matrixVec
              (fun i j => (BV : Matrix (Fin d) (Fin d) (inertiaFixedField F)) i j)
              (fun i => algebraMap (fixedFieldIntegers F) (inertiaFixedField F) (a i)) := by
  classical
  let := (residueToFixedField F).toAlgebra
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let Λ : Submodule (fixedFieldIntegers F) (Fin d → inertiaFixedField F) :=
    { carrier := {v | ∃ g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints,
        RelativeRoot.HeisenbergNormalForm.chartVec heW.1
          (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g = v}
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
        exact ⟨g * g', Subgroup.mul_mem _ hg hg',
          RelativeRoot.HeisenbergNormalForm.chartVec_mul _ _ _ _ g g'⟩
      zero_mem' := ⟨1, Subgroup.one_mem _,
        RelativeRoot.HeisenbergNormalForm.chartVec_one _ _ _ _⟩
      smul_mem' := by
        rintro a _ ⟨g, hg, rfl⟩
        obtain ⟨u₁, u₂, hu⟩ := VectorBilinearCoordinate.exists_units_add a
        obtain ⟨g₁, hg₁, hv₁, -⟩ := P.exists_scaled_mem_integralPoints hU ψ N heW hb u₁ hg
        obtain ⟨g₂, hg₂, hv₂, -⟩ := P.exists_scaled_mem_integralPoints hU ψ N heW hb u₂ hg
        refine ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, ?_⟩
        rw [RelativeRoot.HeisenbergNormalForm.chartVec_mul, hv₁, hv₂, ← add_smul, ← map_add,
          ← hu, algebraMap_smul] }
  -- finite generation from a common denominator
  obtain ⟨b, hb0, hB⟩ := P.exists_chartVec_denominator hU ψ N heW hb
  have hb' : algebraMap (fixedFieldIntegers F) (inertiaFixedField F) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have hfg : Λ.FG := by
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun l : Fin d =>
      (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) b)⁻¹ •
        (Pi.single l 1 : Fin d → inertiaFixedField F))) ?_
    rintro _ ⟨g, hg, rfl⟩
    choose r hr using hB g hg
    rw [← Finset.univ_sum_single (RelativeRoot.HeisenbergNormalForm.chartVec heW.1
      (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g)]
    refine Submodule.sum_mem _ fun l _ => ?_
    have hl : (Pi.single l (RelativeRoot.HeisenbergNormalForm.chartVec heW.1
        (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g l) : Fin d → inertiaFixedField F) =
        r l • ((algebraMap (fixedFieldIntegers F) (inertiaFixedField F) b)⁻¹ •
          (Pi.single l 1 : Fin d → inertiaFixedField F)) := by
      funext i
      by_cases h : i = l
      · subst h
        rw [Pi.single_eq_same, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one, Algebra.smul_def, hr, mul_comm (algebraMap (fixedFieldIntegers F)
            (inertiaFixedField F) b), mul_assoc, mul_inv_cancel₀ hb', mul_one]
      · simp [Pi.single_eq_of_ne h]
    rw [hl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  -- spanning from scaled rational points
  have hspan : Submodule.span (inertiaFixedField F) (Λ : Set (Fin d → inertiaFixedField F)) =
      ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (inertiaFixedField F) (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [Pi.basisFun_apply]
    obtain ⟨c, g, hg, hgv⟩ := P.exists_chartVec_eq_smul hU ψ N heW hb (Pi.single l 1)
    have hc : algebraMap F (inertiaFixedField F) (c : F) ≠ 0 := by simp
    have heq : (Pi.single l 1 : Fin d → inertiaFixedField F) =
        (algebraMap F (inertiaFixedField F) (c : F))⁻¹ •
          RelativeRoot.HeisenbergNormalForm.chartVec heW.1
            (P.doubleRootCoordinates hP _ h2a).2.2.1 hb g := by
      rw [hgv]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [inv_mul_cancel_left₀ hc]
      by_cases h : i = l
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  have : Submodule.IsLattice (inertiaFixedField F) Λ := ⟨hfg, hspan⟩
  obtain ⟨B, hB'⟩ := IntegralModel.exists_matrix_of_isLattice Λ
  refine ⟨transposeUnit B, fun g hg => ?_, fun a => ?_⟩
  · obtain ⟨c, hc⟩ := (hB' _).mp ⟨g, hg, rfl⟩
    refine ⟨c, ?_⟩
    rw [transposeUnit_val, matrixVec_transpose]
    exact hc
  · obtain ⟨g, hg, hgv⟩ := (hB' _).mpr ⟨a, rfl⟩
    refine ⟨g, hg, ?_⟩
    rw [transposeUnit_val, matrixVec_transpose, hgv]
    rfl

end Scaling

section Assembly

variable (hU : AffineRootGroupModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The integral points of a multipliable root model are adapted.** Given the description
of the depth-zero fixer of a lifted apartment point in a relative root group over `F^ur`
(`UnramifiedRootFiberOneStabilizerStatement`), let `ψ` be an affine root whose derivative `a`
is multipliable, and fix a Heisenberg normal form of `U_a` with weight vector coordinates on
`U_a/U_{2a}` in which the cocycle is bilinear. Then there are adapted chart data `D` whose model
has the same integral points over the integers of `F^ur` as the root model `𝒰_ψ`. -/
theorem exists_adaptedChart_integralPoints (hfix : UnramifiedRootFiberOneStabilizerStatement.{u})
    (ψ : P.affineRoots) {h2a : 2 • (P.affineRootDerivative ψ).1 ∈ relativeRoots P.i}
    (N : RelativeRoot.HeisenbergNormalForm (P.rootQuotientDatum hP (P.affineRootDerivative ψ) h2a))
    {d : ℕ} {e : ∀ T : Over (Spec (CommRingCat.of F)),
      (T ⟶ (P.rootQuotientDatum hP (P.affineRootDerivative ψ) h2a).V.X) ≃*
        Multiplicative (Fin d → Γ(T.left, ⊤))}
    (heW : RelativeRoot.IsWeightVectorCoordinates
      (P.rootQuotientDatum hP (P.affineRootDerivative ψ) h2a).action
        (P.affineRootDerivative ψ).1 e)
    (hb : RelativeRoot.IsBilinearVectorPairing e
      (P.doubleRootCoordinates hP (P.affineRootDerivative ψ) h2a).2.1 N.cocycle) :
    ∃ D : N.AdaptedChart e (P.doubleRootCoordinates hP _ h2a).2.1 (fixedFieldIntegers F)
        (inertiaFixedField F),
      (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints =
        (D.model heW.1 (P.doubleRootCoordinates hP _ h2a).2.2.1 hb).integralPoints := by
  let := (residueToFixedField F).toAlgebra
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  obtain ⟨BV, hV, hV'⟩ := P.exists_vec_lattice hU ψ N heW hb
  have hβ := P.hasNoHigherRoots_doubleRelativeRoot hP (P.affineRootDerivative ψ) h2a
  obtain ⟨z, hz⟩ := P.exists_affineRoot_eq_zero ψ
  obtain ⟨B, hB⟩ := P.exists_oneStabilizer_coordinateLattice hfix
    (P.doubleRelativeRoot (P.affineRootDerivative ψ) h2a) hβ z
  have hmodel := P.affineRootModel_baseChangeUnramified_map hU hP ψ P.unramifiedApartmentLift.1
    P.unramifiedApartmentLift.2 z hz
  have hinj : Function.Injective (rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ)))) := by
    have : Mono ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ))).hom.hom :=
      (RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F) P.i
        (P.affineRootDerivative ψ).1 (P.rootGroupInclusion_isRepresentedBy _)).1
    intro x y h
    exact (cancel_mono _).mp h
  have hmap : ∀ w : rationalPoints (baseChanged F (inertiaFixedField F)
      (P.rootGroupScheme (P.doubleRelativeRoot (P.affineRootDerivative ψ) h2a))),
      rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
          (P.rootGroupInclusion (P.affineRootDerivative ψ)))
        (rationalPoints.map ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map
          N.inclusion) w) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.doubleRelativeRoot (P.affineRootDerivative ψ) h2a))) w := by
    intro w
    refine (rationalPoints_map_comp' _ _ w).symm.trans
      (congrArg (fun f => rationalPoints.map f w) ?_)
    rw [← Functor.map_comp, N.inclusion_comp]
  refine RelativeRoot.HeisenbergNormalForm.exists_adaptedChart_of_subgroup heW.1
    (P.doubleRootCoordinates hP _ h2a).2.2.1 hb _ BV (transposeUnit B) hV hV' ?_
    (fun u g hg => P.exists_scaled_mem_integralPoints hU ψ N heW hb u hg)
    VectorBilinearCoordinate.exists_units_add VectorBilinearCoordinate.exists_unit_isUnit_one_sub
  intro g hg0
  obtain ⟨w, rfl, hc⟩ := RelativeRoot.HeisenbergNormalForm.exists_eq_map_inclusion_of_chartVec_eq_zero
    heW.1 (P.doubleRootCoordinates hP _ h2a).2.2.1 hb (inertiaFixedField F) g hg0
  rw [hc, ← Subgroup.mem_map_iff_mem hinj, hmodel, Subgroup.mem_inf, hmap, hB w]
  simp only [transposeUnit_val, matrixVec_transpose]
  constructor
  · rintro ⟨-, c, hc'⟩
    exact ⟨c, hc'⟩
  · rintro ⟨c, hc'⟩
    exact ⟨⟨_, hmap w⟩, c, hc'⟩

/-- The chart of a multipliable root from a Heisenberg normal form and weight vector
coordinates on the quotient. -/
def weightChart {α : relativeRoots P.i} {h2a : 2 • α.1 ∈ relativeRoots P.i}
    (N : RelativeRoot.HeisenbergNormalForm (P.rootQuotientDatum hP α h2a)) {d : ℕ}
    (e : ∀ T : Over (Spec (CommRingCat.of F)),
      (T ⟶ (P.rootQuotientDatum hP α h2a).V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤)))
    (heW : RelativeRoot.IsWeightVectorCoordinates (P.rootQuotientDatum hP α h2a).action α.1 e)
    (hb : RelativeRoot.IsBilinearVectorPairing e (P.doubleRootCoordinates hP α h2a).2.1
      N.cocycle) :
    P.MultipliableRootChart hP α h2a :=
  ⟨N, d, e, heW.1, hb⟩

/-- **Charts from weight coordinates have adapted integral points**, given
`UnramifiedRootFiberOneStabilizerStatement`. -/
theorem hasAdaptedIntegralPoints_weightChart
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u}) {α : relativeRoots P.i}
    {h2a : 2 • α.1 ∈ relativeRoots P.i}
    (N : RelativeRoot.HeisenbergNormalForm (P.rootQuotientDatum hP α h2a)) {d : ℕ}
    (e : ∀ T : Over (Spec (CommRingCat.of F)),
      (T ⟶ (P.rootQuotientDatum hP α h2a).V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤)))
    (heW : RelativeRoot.IsWeightVectorCoordinates (P.rootQuotientDatum hP α h2a).action α.1 e)
    (hb : RelativeRoot.IsBilinearVectorPairing e (P.doubleRootCoordinates hP α h2a).2.1
      N.cocycle) :
    P.HasAdaptedIntegralPoints hU (P.weightChart hP N e heW hb) := by
  intro ψ h
  subst h
  exact P.exists_adaptedChart_integralPoints hU hP hfix ψ N heW hb

end Assembly

end ParahoricBuildingData

/-- **Existence of charts with adapted integral points**, from the description of the
depth-zero fixer of a lifted apartment point in a relative root group over `F^ur`. -/
theorem multipliableRootAdaptedChart (hfix : UnramifiedRootFiberOneStabilizerStatement.{u}) :
    MultipliableRootAdaptedChartStatement.{u} := by
  intro F _ _ _ _ G _ P hU hP α h2a
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  have hα0 : α.1 ≠ 0 := P.relativeRoot_ne_zero α
  have hhigh : ∀ n : ℕ, 3 ≤ n → n • α.1 ∉ relativeRoots P.i :=
    fun _ hn => P.nsmul_not_mem_relativeRoots_of_three_le hP α hn
  obtain ⟨N⟩ := RelativeRoot.nonempty_heisenbergNormalForm (P.rootQuotientDatum hP α h2a) hS hα0
    hhigh
  obtain ⟨d, e, heW⟩ := (P.rootQuotientDatum hP α h2a).weightVectorStructure.1
  have hb := N.isBilinearVectorPairing_cocycle hS hα0 heW
    (P.doubleRootCoordinates hP α h2a).2.2
  exact ⟨P.weightChart hP N e heW hb, P.hasAdaptedIntegralPoints_weightChart hU hP hfix N e heW hb⟩

/-- **The Moy–Prasad isomorphism for root blocks of multipliable relative roots**, from the
description of the depth-zero fixer of a lifted apartment point in a relative root group over
`F^ur`. -/
theorem multipliableRootBlockIsomorphism_of_oneStabilizer
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u}) :
    MultipliableRootBlockIsomorphismStatement.{u} :=
  multipliableRootBlockIsomorphism_of_adaptedChart hfix (multipliableRootAdaptedChart hfix)

end Langlands.Geometry.Building
