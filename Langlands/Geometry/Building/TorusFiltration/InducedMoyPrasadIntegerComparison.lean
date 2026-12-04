import Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadModelEvaluation
import Langlands.BruhatTits.IntegralModels.WeilCongruenceLieEvaluationProof

/-! # Agreement of the two torus comparisons in an induced Weil presentation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels
open Langlands.LocalGalois.Separable Langlands.GroupScheme.IntegralModel Langlands.LocalField
open scoped CategoryTheory.MonObj NNReal TensorProduct Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096

namespace Langlands.BruhatTits.IntegralModels.WeilCongruence

private theorem congruenceLieHom_of_model_eq
    (A : Type u) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [IsLocalRing A]
    {C : Type u} [CommRing C] [Algebra A C] [Module.Finite A C] [Module.Free A C]
    (J : Ideal C) (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    (B : Type u) [CommRing B] [Algebra K B] [Module.Finite K B]
    (e : K ⊗[A] C ≃ₐ[K] B) (a : A) (ha : a ≠ 0) (hJ : algebraMap A C a ∈ J)
    (M : IntegralModel A K (WeilGm.groupScheme (CommRingCat.of K) B))
    (hM : M = integralModel A K J B e a ha hJ) (hS : M.IsSmooth)
    {n m : ℕ+} (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (g : M.congruenceSubgroupAt n)
    (b : (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A)) (X : M.LieModule)
    (hg : (WeilGm.rationalUnitsEquiv K B g.val).val - 1 = algebraMap A K b.val •
      WeilGm.lieCoefficientEquiv K B (GenericLie.equiv A _ (M.lieMap X))) :
    M.congruenceLieHom hS h hm g = Multiplicative.ofAdd (Submodule.Quotient.mk
      ⟨(b : A) • M.lieMap X, Submodule.smul_mem_smul b.property ⟨X, rfl⟩⟩) := by
  subst M
  rw [lieCoefficientEquiv_lieMap] at hg
  have hg' : (WeilGm.rationalUnitsEquiv K B g.val : B) =
      1 + algebraMap A K b.val • e (1 ⊗ₜ (lieIdealEquiv A J X).val) :=
    sub_eq_iff_eq_add'.mp hg
  have key := congruenceLieEvaluation A K C J B e a ha hJ n m h hm b.val b.property
    (lieIdealEquiv A J X).val X rfl g hg'
  -- The two sides differ only in proof arguments of the generic Weil torus; `convert`
  -- closes them by proof irrelevance without unfolding the torus.
  convert key

end Langlands.BruhatTits.IntegralModels.WeilCongruence

namespace Langlands.Geometry.Building.InducedTorusShallow

open Langlands.BruhatTits.IntegralModels.InducedTorusShallow

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F

variable {I : Type u} [Fintype I]
  (E : I → IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [∀ i, FiniteDimensional (inertiaFixedField F) (E i)]

local notation "B" => (∀ i, E i)

private local instance factorAlgebra : ∀ i, Algebra K (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance factorModule : ∀ i, Module K (E i) := fun i =>
  @Algebra.toModule _ _ _ _ (factorAlgebra F E i)
private local instance factorSMul : ∀ i, SMul K (E i) :=
  fun i => (factorAlgebra F E i).toSMul
private local instance coefficientAlgebra : Algebra K B := Pi.algebra _ _
private local instance coefficientModule : Module K B := @Algebra.toModule _ _ _ _
  (coefficientAlgebra F E)
private local instance coefficientSMul : SMul K B := (coefficientAlgebra F E).toSMul
private local instance coefficientFinite : Module.Finite K B := Module.Finite.pi
private local instance coefficientProjective : Module.Projective K B :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B)

local notation "W" => WeilGm.commGroupScheme (CommRingCat.of K) B

private local instance coefficientTorusAffine : IsAffine (W).X.left := by
  change IsAffine (Spec _)
  infer_instance

private local instance coefficientPointsComm : IsMulCommutative (rationalPoints (W).toGrp) :=
  (isCommMonObj_iff_isMulCommutative _).mp (WeilGm.isCommMonObj (CommRingCat.of K) B) _

private local instance integersDVR : IsDiscreteValuationRing O :=
  (fixedFieldIntegers_strictHenselian F).1

attribute [local instance high] GenericLie.instIsScalarTower

local notation "C" => productIntegers F E
local notation "J" => depthIdeal F E
local notation "π" => baseUniformizer F
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "𝔪" => IsLocalRing.maximalIdeal O

attribute [local irreducible] depthModel minimalCongruentMoyPrasadHom IntegralModel.congruenceLieHom

set_option maxHeartbeats 1000000 in
private theorem depthModel_congruenceLieHom_of_coefficient (q : ℝ≥0)
    {n m : ℕ+} (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (g : (depthModel F E q).congruenceSubgroupAt n)
    (b : (𝔪 ^ (n : ℕ) : Ideal O)) (X : (depthModel F E q).LieModule)
    (hg : (WeilGm.rationalUnitsEquiv K B g.val).val - 1 =
      algebraMap O K b.val • depthLieCoordinates F E ((depthModel F E q).lieMap X)) :
    (depthModel F E q).congruenceLieHom (depthModel_smooth F E q) h hm g =
      Multiplicative.ofAdd (Submodule.Quotient.mk
        ⟨(b : O) • (depthModel F E q).lieMap X, Submodule.smul_mem_smul b.property ⟨X, rfl⟩⟩) := by
  let c : O := π ^ ⌈q⌉₊
  let hc : c ≠ 0 := pow_ne_zero _ (baseUniformizer_ne_zero F)
  let hj : algebraMap O C c ∈ J q := uniformizer_pow_mem_depthIdeal F E q
  let e : K ⊗[O] C ≃ₐ[K] B := productTensorEquiv F E
  let N := WeilCongruence.integralModel O K (J q) B e c hc hj
  have heq : depthModel F E q = N := depthModel_eq F E q
  have hcalc := WeilCongruence.congruenceLieHom_of_model_eq O (J q) K B e c hc hj
    (depthModel F E q) heq (depthModel_smooth F E q) h hm g b X hg
  exact hcalc

private theorem depthModel_points_le (hW : IsInducedTorus W) (q : ℝ≥0) :
    (depthModel F E q).integralPoints ≤ minimalCongruentPoints F W hW.isTorus q := by
  by_cases hq : q = 0
  · subst q
    let S := localTorusSplittingData F W hW.isTorus
    rw [points_eq_standard_of_induced F W hW 0,
      localTorusFiltration_zero F S.L W hW.isTorus S.splits,
      inducedTorusIwahori F W S.L S.splits hW,
      ← characterValuationKernel_eq_of_isEquiv (MaximalUnramified.valuation_isEquiv F)]
    exact (depthModel F E 0).integralPoints_le_characterValuationKernel fun a =>
      ((MaximalUnramified.valuation_isEquiv F).le_one_iff_le_one).mpr a.property
  · exact (depthModel_integralPoints_eq_minimalCongruent F E hW (pos_of_ne_zero hq)).le

private theorem depthModel_congruenceSubgroupAt_eq (hW : IsInducedTorus W) (q : ℝ≥0)
    (n : ℕ+) : (depthModel F E q).congruenceSubgroupAt n =
      minimalCongruentPoints F W hW.isTorus (q + (n : ℕ)) := by
  let M := depthModel F E q
  have h₁ : M.congruenceSubgroupAt 1 = minimalCongruentPoints F W hW.isTorus (q + 1) := by
    rw [M.congruenceSubgroupAt_one, depthModel_congruenceSubgroup]
    exact depthModel_integralPoints_eq_minimalCongruent F E hW (by positivity)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let N := M.positiveCongruenceModel hϖ 1
  have hN : N.IsSmooth := by
    have h := (IntegralModel.dilatationStructure.2 O K (W).toGrp M ϖ hϖ
      (depthModel_smooth F E q) 1).1
    rwa [M.congruenceModel_coe_pnat] at h
  have hp : N.integralPoints = minimalCongruentPoints F W hW.isTorus (q + 1) :=
    (M.integralPoints_positiveCongruenceModel hϖ 1).trans h₁
  induction n using PNat.recOn with
  | one => simpa using h₁
  | succ k _ =>
    rw [add_comm k 1, ← M.congruenceSubgroupAt_positiveCongruenceModel hϖ 1 k]
    have he := congruenceSubgroupAt_eq_minimalCongruentPoints F W hW.isTorus (q + 1) k hN hp
    simpa only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one, add_assoc] using he

private theorem depthModel_lieLatticeAt_eq (hW : IsInducedTorus W)
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (q : ℝ≥0) (n : ℕ+) :
    (depthModel F E q).lieLatticeAt n = minimalCongruentLie F W hW.isTorus (q + (n : ℕ)) := by
  let M := depthModel F E q
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  change (𝔪 ^ (n : ℕ) : Ideal O) • M.lieLattice = _
  rw [← h𝔩 O K (W).toGrp M ϖ hϖ (n : ℕ)]
  have hN := (IntegralModel.dilatationStructure.2 O K (W).toGrp M ϖ hϖ (depthModel_smooth F E q) n).1
  exact lieLattice_eq_minimalCongruentLie F W hW.isTorus _ hN
    ((M.integralPoints_congruenceModel hϖ n).trans (depthModel_congruenceSubgroupAt_eq F E hW q n))

set_option maxHeartbeats 1100000 in
private theorem pointwise_integer_agreement (hW : IsInducedTorus W)
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hs : s ≤ r + ⌊r⌋₊)
    (g : minimalCongruentPoints F W hW.isTorus r) :
    minimalCongruentMoyPrasadHom F W hW.isTorus h𝔩 r s hr hs g =
      Multiplicative.ofAdd (Submodule.Quotient.mk
        (minimalCongruentWeilDifference F E hW r (zero_lt_one.trans_le hr) g)) := by
  let q := torusMoyPrasadBase r
  let n := torusMoyPrasadLevel r hr
  let M := depthModel F E q
  let hM := depthModel_smooth F E q
  have hp : M.congruenceSubgroupAt n = minimalCongruentPoints F W hW.isTorus r := by
    have he := depthModel_congruenceSubgroupAt_eq F E hW q n
    rwa [torusMoyPrasadBase_add_level] at he
  have hl : M.lieLatticeAt n = minimalCongruentLie F W hW.isTorus r := by
    have he := depthModel_lieLatticeAt_eq F E hW h𝔩 q n
    rwa [torusMoyPrasadBase_add_level] at he
  let Y := minimalCongruentWeilDifference F E hW r (zero_lt_one.trans_le hr) g
  let x : M.congruenceSubgroupAt n := ⟨g.val, hp.ge g.property⟩
  have hYn : Y.val ∈ M.lieLatticeAt n := hl.ge Y.property
  obtain ⟨b, X, hXY⟩ := @exists_smul_lieMap_of_mem_lieLatticeAt O K _ _ _ _ _ _ _
    (W).toGrp _ M n Y.val hYn
  have hg : (WeilGm.rationalUnitsEquiv K B x.val).val - 1 =
      algebraMap O K b.val • depthLieCoordinates F E (M.lieMap X) := by
    have he := minimalCongruentWeilDifference_coordinate F E hW r (zero_lt_one.trans_le hr) g
    change depthLieCoordinates F E Y.val = _ at he
    rw [← hXY, ← IsScalarTower.algebraMap_smul K, (depthLieCoordinates F E).map_smul] at he
    exact he.symm
  let Xₙ : M.lieLatticeAt n := ⟨(b : O) • M.lieMap X,
    Submodule.smul_mem_smul b.property ⟨X, rfl⟩⟩
  have hn : n ≤ 2 * n := by
    rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  have hm : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
    rw [PNat.mul_coe, PNat.val_ofNat]
  have hcalc := depthModel_congruenceLieHom_of_coefficient F E q hn hm x b X hg
  have hInc : M.integralPoints ≤ minimalCongruentPoints F W hW.isTorus q :=
    depthModel_points_le F E hW q
  have hcomparison := @minimalCongruentMoyPrasadHom_of_model F _ _ _ _ W
    (coefficientTorusAffine F E) hW.isTorus h𝔩 hF r s hr hs M hM hInc g Y
  have hx : x.val = g.val := rfl
  have hXₙ : Xₙ.val = Y.val := hXY
  have hresult := hcomparison x Xₙ hx hXₙ hcalc
  exact hresult

/-- The integer-depth map agrees with the induced coefficient difference in any
fixed Weil presentation throughout the range of KP Proposition B.10.16. -/
theorem minimalCongruentMoyPrasad_eq_ofWeil (hW : IsInducedTorus W)
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊)
    (h₂r : s ≤ 2 * r) :
    minimalCongruentMoyPrasad F W hW.isTorus h𝔩 hF r s hr hrs hs =
      (minimalCongruentMoyPrasadOfWeil F E hW r s (zero_lt_one.trans_le hr) hrs h₂r).toMonoidHom := by
  apply MonoidHom.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  rw [minimalCongruentMoyPrasad_mk]
  change _ = minimalCongruentMoyPrasadOfWeil F E hW r s (zero_lt_one.trans_le hr) hrs h₂r
    (QuotientGroup.mk g)
  rw [minimalCongruentMoyPrasadOfWeil_mk]
  exact pointwise_integer_agreement F E hW h𝔩 hF r s hr hs g

end Langlands.Geometry.Building.InducedTorusShallow
