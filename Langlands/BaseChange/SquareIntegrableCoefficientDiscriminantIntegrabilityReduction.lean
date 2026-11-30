import Langlands.BaseChange.GeneralLinearSchwartzDiscriminantIntegrabilityStatement
import Langlands.BaseChange.PadicSquareIntegrableNotInduced
import Langlands.BaseChange.SquareIntegrableCoefficientDiscriminantIntegrabilityStatement
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.GroupScheme.Derived.GeneralLinearCenter
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecayProof
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Discriminant-weighted coefficient integrability from the Schwartz majorant -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange

open Aubert.General Aubert.General.RationalPointFamily
open GroupScheme HarishChandraSchwartz JacquetLanglands Plancherel
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

universe u uW

private theorem mem_generalLinearNormKernel_of_order_zero
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    (g : rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))
    (hg : (determinantOrder F n
      (GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F g)).toAdd = 0) :
    g ∈ rationalCommonNormKernel
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) := by
  apply (mem_rationalCommonNormKernel_iff_valuation _ g).mpr
  intro χ
  obtain ⟨k, rfl⟩ := GroupScheme.GeneralLinear.rationalCharacter_eq_zsmul_determinant χ
  let d := GroupScheme.GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of F)
  have hp : rationalCharacterEval (k • d) g = rationalCharacterEval d g ^ k := by
    unfold rationalCharacterEval
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, characterEval_zsmul k d _ g, map_zpow]
  have hd : rationalCharacterEval
      (GroupScheme.GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of F)) g =
      GeneralLinear.determinant (GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F g) := by
    -- The coordinate-ring identification sends evaluation of the determinant to the matrix determinant.
    rw [rationalCharacterEval, MonoidHom.comp_apply,
      GroupScheme.GeneralLinear.characterEval_determinantCharacter]
    exact (Matrix.GeneralLinearGroup.map_det _ _).symm
  change (rationalCharacterValuation _ g).toAdd (k • d) = 0
  rw [rationalCharacterValuation_apply, hp, map_zpow, toAdd_zpow]
  change k • (fieldOrderUnits F (rationalCharacterEval
    (GroupScheme.GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of F)) g)).toAdd = 0
  rw [hd]
  change k • (determinantOrder F n
    (GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F g)).toAdd = 0
  rw [hg, smul_zero]

private theorem measurable_discriminantSqrtInv
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [MeasurableSpace (GeneralLinear n F)]
    [BorelSpace (GeneralLinear n F)] :
    Measurable fun g : GeneralLinear n F =>
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹ :=
  (Real.continuous_sqrt.comp ((continuous_residueNormalizedAbsoluteValue F).comp
    continuous_weylDiscriminant)).measurable.inv

private theorem rationalXi_congr_compact
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom X.X.hom] [LocallyOfFiniteType X.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ X}
    {ν : cocharacterLattice S} {K L : Subgroup (rationalPoints X)}
    (hK : IsCompact (K : Set (rationalPoints X)))
    (hL : IsCompact (L : Set (rationalPoints X)))
    (hI : IsIwasawaPair (standardParabolicPoints i ν ∅) K)
    (hJ : IsIwasawaPair (standardParabolicPoints i ν ∅) L)
    (h : K = L) : rationalXi hK hI = rationalXi hL hJ := by
  subst L
  rfl

/-- The discriminant-weighted integrability of the positive Schwartz majorant implies
Clozel's coefficient estimate on the determinant window. -/
def SquareIntegrableCoefficientDiscriminantIntegrabilityReductionStatement.{u', uW'} : Prop :=
  GeneralLinearSchwartzDiscriminantIntegrabilityStatement.{u'} →
    SquareIntegrableCoefficientDiscriminantIntegrabilityStatement.{u', uW'}

set_option maxHeartbeats 1200000 in
/-- Apply rapid decay on each of the finitely many determinant shells. -/
theorem squareIntegrableCoefficientDiscriminantIntegrabilityReduction :
    SquareIntegrableCoefficientDiscriminantIntegrabilityReductionStatement.{u, uW} := by
  classical
  intro hS F _ _ _ _ _ n _ _ μG _ W _ _ π hπ v ℓ
  by_cases hn : 0 < n
  swap
  · have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have he : degreeWindow (determinantOrder F 0) 0 0 = ∅ := by
      ext g
      simp [degreeWindow]
    simp [he]
  let G := GeneralLinear n F
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let Z := Subgroup.center G
  let : MeasurableSpace (G ⧸ Z) := centralQuotientMeasurableSpace F n
  have : BorelSpace (G ⧸ Z) := ⟨rfl⟩
  let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  have hX : IsConnectedReductive X := isConnectedReductive_generalLinear F (Fin n)
  have : IsAffineHom X.X.hom := hX.isAffineHom
  have : Smooth X.X.hom := hX.smooth
  let S := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
  let i : S.toGrp ⟶ X := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
  have hi : IsMaximalSplitTorus i :=
    GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  let ν : cocharacterLattice S := GL.upperCocharacter F n
  have hanti := GL.upperCocharacter_strictAnti F n
  have hν : IsGenericCocharacter i ν := GL.upperCocharacter_generic F n
  obtain ⟨K, hK, hKc, -, -, hBasis, hCartan, -⟩ := generalLinearPacketCompact F n ν hanti
  have hIwasawa : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup :=
    hK.symm ▸ (generalLinearIntegralCompact F n ν hanti).2.1
  let ρ : MatrixRepresentation X (Fin n) := 𝟙 X
  let H := rationalPoints X
  have : IsTopologicalGroup H := rationalPoint_isTopologicalGroup F X
  have : LocallyCompactSpace H := rationalPoint_locallyCompactSpace F X
  let e : H ≃ₜ* G := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
  let A : SmoothRep.{0, u, uW} ℂ H := SmoothRep.pullback e (SmoothRep.of π hπ.isAdmissible.1)
  let s := GroupScheme.GeneralLinear.scalarTorus (Fin n) (CommRingCat.of F)
  have hs : IsSplitComponent s := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent F
  let C := (rationalPoints.map s).range
  have hC : C ≤ Subgroup.center H := hs.isCentralSplitTorus.isCentral.range_le_center
  have hcenter : C = Subgroup.center H := by
    rw [← rationalCenterComparison F X hX]
    change C = (GroupScheme.center X).carrier (Over.mk (𝟙 _))
    rw [← GroupScheme.GeneralLinear.range_scalarTorus_eq_center (Fin n) (CommRingCat.of F)]
    rfl
  let : C.Normal := C.normal_of_le_center hC
  let : MeasurableSpace (H ⧸ C) := borel _
  have : BorelSpace (H ⧸ C) := ⟨rfl⟩
  have hmap : C.map e.toMonoidHom = Z := by
    rw [hcenter]
    exact Subgroup.map_center_eq e.toMulEquiv
  let eqZ := quotientContinuousMulEquiv e Z C hmap
  let μC : Measure (H ⧸ C) := Measure.haar
  have : μC.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let μZ := μC.map eqZ
  have : μZ.IsHaarMeasure := eqZ.isHaarMeasure_map μC
  have hA : IsSquareIntegrableModCentralSubgroup C hC A.representation μC :=
    (isSquareIntegrableModCentralSubgroup_comp_iff e Z le_rfl C hC hmap μZ μC rfl π).mpr
      ((isSquareIntegrableModCentralSubgroup_center_iff π μZ).mpr (hπ μZ))
  have hdec := hasRapidlyDecreasingCoefficientsOn_of_squareIntegrable
    K.isOpen hKc hIwasawa hX hi hν hKc hBasis hCartan ρ hs μC A hA
  let N := rationalCommonNormKernel X
  let f : H → ℂ := fun x => ℓ.val (π (e x) v)
  have hdec' (a : H) : IsRapidlyDecreasingOn (rationalXi hKc hIwasawa)
      (rationalHeight ρ) N (fun x => f (a * x)) := by
    let ℓ' : SmoothDual A.representation :=
      ⟨A.representation.dual a⁻¹ ℓ.val,
        (smoothSubrepresentation A.representation.dual).apply_mem_toSubmodule _
          ((isSmoothVector_dual_comp_continuousMulEquiv_iff π e ℓ.val).mpr ℓ.property)⟩
    have heq : (fun x => ℓ'.val (A.representation x v)) = fun x => f (a * x) := by
      funext x
      change ℓ.val (A.representation (a⁻¹)⁻¹ (A.representation x v)) =
        ℓ.val (A.representation (a * x) v)
      rw [inv_inv, A.representation.map_mul]
      rfl
    rw [← heq]
    exact hdec v ℓ'
  have hKc' : IsCompact
      (((GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)).integralPoints :
        Subgroup H) : Set H) := hK ▸ hKc
  have hIwasawa' := (generalLinearIntegralCompact F n ν hanti).2.1
  obtain ⟨r, hr⟩ := hS F n hn hKc' hIwasawa' μG
  have hr' : IntegrableOn
      (fun g : G => (Real.sqrt
          (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹ *
        (rationalXi hKc hIwasawa (e.symm g) * (1 + rationalHeight ρ (e.symm g)) ^ (-r)))
      (degreeWindow (determinantOrder F n) n 0) μG := by
    rw [rationalXi_congr_compact hKc hKc' hIwasawa hIwasawa' hK]
    exact hr
  have ht := rationalTranslationWeights K.isOpen hKc hIwasawa ρ
  let R := Finset.Ico (0 : ℤ) (n : ℤ)
  let w : H →* Multiplicative ℤ := (determinantOrder F n).comp e.toMonoidHom
  let a (k : ℤ) : H := if h : ∃ x : H, (w x).toAdd = k then h.choose else 1
  choose c hc using fun k : ℤ => ht.exists_norm_le_of_mem_coset (hdec' (a k)) r
  let bound := ∑ k ∈ R, |c k|
  have hpointwise (g : G) (hg : g ∈ degreeWindow (determinantOrder F n) n 0) :
      ‖ℓ.val (π g v)‖ ≤ bound *
        (rationalXi hKc hIwasawa (e.symm g) * (1 + rationalHeight ρ (e.symm g)) ^ (-r)) := by
    let x := e.symm g
    let k := (w x).toAdd
    have hk : k = (determinantOrder F n g).toAdd := by
      change (determinantOrder F n (e (e.symm g))).toAdd = _
      rw [e.apply_symm_apply]
    have hkR : k ∈ R := by
      rw [hk, Finset.mem_Ico]
      change 0 ≤ (determinantOrder F n g).toAdd ∧
        (determinantOrder F n g).toAdd < 0 + (n : ℤ) at hg
      simpa only [zero_add] using hg
    have hrep : (w (a k)).toAdd = k := by
      have h : ∃ y : H, (w y).toAdd = k := ⟨x, rfl⟩
      change (w (if h : ∃ y : H, (w y).toAdd = k then h.choose else 1)).toAdd = k
      rw [dite_eq_left h]
      exact h.choose_spec
    have horder : (w ((a k)⁻¹ * x)).toAdd = 0 := by
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, hrep, neg_add_cancel]
    have hx : (a k)⁻¹ * x ∈ N := mem_generalLinearNormKernel_of_order_zero _ horder
    have hnonneg : 0 ≤ rationalXi hKc hIwasawa x * (1 + rationalHeight ρ x) ^ (-r) :=
      mul_nonneg (ht.pos x).le (Real.rpow_nonneg (by linarith [ht.nonneg x]) _)
    have hc_bound : c k ≤ bound :=
      (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hkR)
    calc
      ‖ℓ.val (π g v)‖ = ‖f x‖ := by simp [f, x]
      _ ≤ c k * rationalXi hKc hIwasawa x * (1 + rationalHeight ρ x) ^ (-r) := hc k x hx
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hc_bound hnonneg
  let D (g : G) := (Real.sqrt
    (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹
  have hD : Measurable D := measurable_discriminantSqrtInv
  have hf : Measurable fun g : G => ‖ℓ.val (π g v)‖ :=
    (matrixCoefficient_isLocallyConstant π ℓ.val v (hπ.isAdmissible.1 v)).continuous.norm.measurable
  refine (hr'.const_mul bound).mono' (hD.mul hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isOpen_degreeWindow_determinantOrder F n 0).measurableSet]
    with g hg
  have hDg : 0 ≤ D g := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hDg (norm_nonneg _))]
  calc
    D g * ‖ℓ.val (π g v)‖ ≤ D g * _ := mul_le_mul_of_nonneg_left (hpointwise g hg) hDg
    _ = _ := by ring

end Langlands.BaseChange
