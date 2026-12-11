import Langlands.Geometry.Manifold.LieGroupIntegrationByParts
import Langlands.Representation.Archimedean.ComplexLinkedLanglandsQuotientDuality
import Langlands.Representation.Archimedean.HarishChandraRadialConjugationTrace

/-! # Bilinear transposition of central differential operators on manifold tests -/

noncomputable section

open Function MeasureTheory
open Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open ComplexLinkedLanglandsQuotientDuality (tr tr_add tr_algebraMap tr_ι tr_mul
  bilin_envelopingAction)
open InfinitesimalCharacter (envInduction)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, ℂ)
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "gen" => UniversalEnvelopingAlgebra.ι ℂ (L := ComplexGroupLieAlgebra I G)
local notation "Test" => ManifoldTestFunction I G
local notation "L" => leftRegularTestEnvelopingAction (G := G) I
local notation "R" => rightRegularTestEnvelopingAction (E := E) (G := G)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem mfderiv_inv_at_identity :
    (mfderiv I I (Inv.inv : G → G) 1 : E →L[ℝ] E) = -ContinuousLinearMap.id ℝ E := by
  have hm := (contMDiff_mul (G := G) I ∞).mdifferentiableAt
    (x := ((1 : G), (1 : G))) (by simp)
  have hmul :
      HasMFDerivAt ((I).prod I) I (fun p : G × G => p.1 * p.2) ((1 : G), (1 : G))
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) := by
    refine hm.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun p => ?_)
    rw [mfderiv_prod_eq_add_apply hm]
    change (mfderiv I I (fun z : G => z * 1) 1) p.1 +
      (mfderiv I I (fun z : G => 1 * z) 1) p.2 = p.1 + p.2
    rw [show (fun z : G => z * 1) = id from funext mul_one,
      show (fun z : G => 1 * z) = id from funext one_mul, mfderiv_id]
    rfl
  have hinv := (contMDiff_inv (G := G) I ∞).mdifferentiableAt (x := (1 : G)) (by simp)
  have hid : HasMFDerivAt I I (id : G → G) 1 (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_id 1
  have hi := hid.prodMk hinv.hasMFDerivAt
  have hmul' :
      HasMFDerivAt ((I).prod I) I (fun p : G × G => p.1 * p.2) ((1 : G), (1 : G)⁻¹)
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) := by
    rw [inv_one]
    exact hmul
  have hd := (hmul'.comp 1 hi).mfderiv
  have hconst : (fun p : G × G => p.1 * p.2) ∘ (fun y : G => (id y, y⁻¹)) = fun _ => 1 := by
    funext y
    exact mul_inv_cancel y
  rw [hconst, mfderiv_const] at hd
  let d : E →L[ℝ] E := mfderiv I I (Inv.inv : G → G) 1
  change d = -ContinuousLinearMap.id ℝ E
  refine ContinuousLinearMap.ext fun X => ?_
  have h := DFunLike.congr_fun hd X
  change 0 = X + d X at h
  change d X = -X
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem left_right_generators_commute (X Y : 𝔤) :
    Commute (L (gen ((1 : ℂ) ⊗ₜ[ℝ] X))) (R (gen ((1 : ℂ) ⊗ₜ[ℝ] Y))) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  let F : G × G → ℂ := fun p => (f : G → ℂ) ((p.1⁻¹ * g) * p.2)
  have hF : ContMDiff ((I).prod I) J ∞ F :=
    f.contMDiff.comp ((contMDiff_fst.inv.mul contMDiff_const).mul contMDiff_snd)
  have h₂ (x : G) : groupDirectionalValue ((I).prod I) (0, Y) F (x, 1) =
      groupDirectionalValue I Y f (x⁻¹ * g) := by
    rw [groupDirectionalValue_prod_snd Y hF]
    simp only [F, groupDirectionalValue, one_mul]
  have h₁ (x : G) : groupDirectionalValue ((I).prod I) (X, 0) F (1, x) =
      leftRegularDirectionalValue I X f (g * x) := by
    rw [groupDirectionalValue_prod_fst X hF, leftRegularDirectionalValue_eq]
    change mvfderiv I (fun y : G => (f : G → ℂ) (((1 : G) * y)⁻¹ * g * x)) 1 X =
      mvfderiv I (fun y : G => (f : G → ℂ) (y⁻¹ * (g * x))) 1 X
    simp only [one_mul, mul_assoc]
  have h := congrFun (groupDirectionalValue_prod_commute X Y hF) ((1 : G), (1 : G))
  rw [groupDirectionalValue_prod_fst X (contMDiff_groupDirectionalValue ((I).prod I) (0, Y) hF),
    groupDirectionalValue_prod_snd Y (contMDiff_groupDirectionalValue ((I).prod I) (X, 0) hF),
    funext h₂, funext h₁] at h
  change (L (gen ((1 : ℂ) ⊗ₜ[ℝ] X)) (R (gen ((1 : ℂ) ⊗ₜ[ℝ] Y)) f) : G → ℂ) g =
    (R (gen ((1 : ℂ) ⊗ₜ[ℝ] Y)) (L (gen ((1 : ℂ) ⊗ₜ[ℝ] X)) f) : G → ℂ) g
  have hR : (R (gen ((1 : ℂ) ⊗ₜ[ℝ] Y)) f : G → ℂ) = groupDirectionalValue I Y f :=
    funext fun x => by rw [rightRegularTestEnvelopingAction_ι_tmul, one_smul]
  have hL : (L (gen ((1 : ℂ) ⊗ₜ[ℝ] X)) f : G → ℂ) = leftRegularDirectionalValue I X f :=
    funext fun x => by
      rw [leftRegularTestEnvelopingAction_ι_tmul, one_smul, leftRegularTestDerivative_apply]
  rw [leftRegularTestEnvelopingAction_ι_tmul, one_smul, leftRegularTestDerivative_apply,
    rightRegularTestEnvelopingAction_ι_tmul, one_smul, hR, hL, leftRegularDirectionalValue_eq]
  change mvfderiv I (fun x => groupDirectionalValue I Y f (x⁻¹ * g)) 1 X =
    groupDirectionalValue I Y (leftRegularDirectionalValue I X f) g
  simpa only [groupDirectionalValue, one_mul] using h

private theorem left_right_enveloping_commute (u v : U) : Commute (L u) (R v) := by
  induction u using envInduction with
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | add a b ha hb => simpa only [map_add] using ha.add_left hb
  | mul a b ha hb => simpa only [map_mul] using ha.mul_left hb
  | ι Z =>
    induction v using envInduction with
    | algebraMap c => rw [AlgHom.commutes]; exact (Algebra.commutes _ _).symm
    | add a b ha hb => simpa only [map_add] using ha.add_right hb
    | mul a b ha hb => simpa only [map_mul] using ha.mul_right hb
    | ι W =>
      induction Z using TensorProduct.inductionOn with
      | add X X' hX hX' => simpa only [map_add] using hX.add_left hX'
      | tmul c X =>
        induction W using TensorProduct.inductionOn with
        | add Y Y' hY hY' => simpa only [map_add] using hY.add_right hY'
        | tmul d Y =>
          rw [show c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
            show d ⊗ₜ[ℝ] Y = d • ((1 : ℂ) ⊗ₜ[ℝ] Y) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
          simpa only [map_smul] using ((left_right_generators_commute X Y).smul_left c).smul_right d

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem leftRegularDirectionalValue_eq_neg_right (X : 𝔤) (f : Test) (g : G) :
    leftRegularDirectionalValue I X f g =
      -groupDirectionalValue I (groupTangentConjugation I g⁻¹ X) f g := by
  let q : G → ℂ := fun y => (f : G → ℂ) (y * g)
  have hq : ContMDiff I J ∞ q := f.contMDiff.comp (contMDiff_id.mul contMDiff_const)
  have hinv := (contMDiff_inv (G := G) I ∞).mdifferentiableAt (x := (1 : G)) (by simp)
  have hchain := mvfderiv_comp_apply_of_eq (1 : G)
    (hq.mdifferentiableAt (x := (1 : G)) (by simp)) hinv inv_one X
  have hmove := groupDirectionalValue_rightTranslation I g
    (groupTangentConjugation I g⁻¹ X) f.contMDiff (1 : G)
  rw [one_mul, groupTangentConjugation_apply_inv] at hmove
  rw [leftRegularDirectionalValue_eq, hmove]
  change mvfderiv I (q ∘ Inv.inv) 1 X =
    -mvfderiv I (fun y : G => (f : G → ℂ) (((1 : G) * y) * g)) 1 X
  rw [hchain, mfderiv_inv_at_identity]
  simp only [neg_apply, map_neg, one_mul, q]
  rfl

private theorem leftEnveloping_eq_rightEnveloping_transpose_at (u : U) (f : Test) (g : G) :
    (L u f : G → ℂ) g = (R (tr (adjointEnveloping I g⁻¹ u)) f : G → ℂ) g := by
  induction u using envInduction generalizing f with
  | algebraMap c =>
    simp only [AlgHom.commutes, tr_algebraMap, Module.algebraMap_end_apply]
  | add a b ha hb =>
    simp only [map_add, tr_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, tr_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha]
    have hc := LinearMap.congr_fun (left_right_enveloping_commute b
      (tr (adjointEnveloping I g⁻¹ a))).eq.symm f
    change R (tr (adjointEnveloping I g⁻¹ a)) (L b f) =
      L b (R (tr (adjointEnveloping I g⁻¹ a)) f) at hc
    rw [hc, hb]
  | ι Z =>
    induction Z using TensorProduct.inductionOn with
    | add Z W hZ hW =>
      simp only [map_add, tr_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hZ, hW]
    | tmul c X =>
      rw [adjointEnveloping_ι_tmul, tr_ι, map_neg, LinearMap.neg_apply,
        leftRegularTestEnvelopingAction_ι_tmul]
      change c • leftRegularDirectionalValue I X f g = -((R
        (gen (c ⊗ₜ[ℝ] groupTangentConjugation I g⁻¹ X)) f : G → ℂ) g)
      rw [leftRegularDirectionalValue_eq_neg_right, rightRegularTestEnvelopingAction_ι_tmul,
        smul_neg]

/-- On central elements fixed by the adjoint action, the left test action is
the right test action of the enveloping transpose. -/
theorem leftEnveloping_eq_rightEnveloping_transpose_of_central
    (hInner : HasInnerComplexAdjoint (G := G) I) (z : U) (hz : ∀ a, Commute z a) (f : Test) :
    L z f = R (tr z) f := by
  apply Subtype.ext
  funext g
  rw [leftEnveloping_eq_rightEnveloping_transpose_at, adjointEnveloping_fixes_center I hInner _ _ hz]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

section HaarPairing

variable [IsFiniteMeasureOnCompacts μ]

omit [FiniteDimensional ℝ E] [Group G] [T2Space G] [LieGroup I ∞ G] in
private theorem integrable_testProduct (f h : Test) :
    Integrable (fun g => (f : G → ℂ) g * (h : G → ℂ) g) μ :=
  (f.contMDiff.continuous.mul h.contMDiff.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

private def testHaarPairing : Test →ₗ[ℂ] Test →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f h => ∫ g, (f : G → ℂ) g * (h : G → ℂ) g ∂μ)
    (fun f h k => by
      simpa only [Submodule.coe_add, Pi.add_apply, add_mul] using
        integral_add (integrable_testProduct μ f k) (integrable_testProduct μ h k))
    (fun c f h => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (fun f h k => by
      simpa only [Submodule.coe_add, Pi.add_apply, mul_add] using
        integral_add (integrable_testProduct μ f h) (integrable_testProduct μ f k))
    (fun c f h => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
        integral_const_mul])

private theorem testHaarPairing_rightTranspose [μ.IsMulRightInvariant] (u : U) (f h : Test) :
    testHaarPairing μ f (R u h) = testHaarPairing μ (R (tr u) f) h := by
  let liftTest : (𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ Test) ≃ (U →ₐ[ℂ] Module.End ℂ Test) :=
    UniversalEnvelopingAlgebra.lift ℂ
  let r := liftTest.symm R
  have hr : liftTest r = R := liftTest.apply_symm_apply R
  have hrGen (Z : 𝔤ℂ) : r Z = R (gen Z) := by
    have hLift : UniversalEnvelopingAlgebra.lift ℂ r (gen Z) = r Z :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ r Z
    change liftTest r (gen Z) = r Z at hLift
    simpa only [hr] using hLift.symm
  have hgen (X : 𝔤) (f h : Test) :
      testHaarPairing μ (r ((1 : ℂ) ⊗ₜ[ℝ] X) f) h +
        testHaarPairing μ f (r ((1 : ℂ) ⊗ₜ[ℝ] X) h) = 0 := by
    rw [hrGen]
    change (∫ g, (R (gen ((1 : ℂ) ⊗ₜ[ℝ] X)) f : G → ℂ) g * (h : G → ℂ) g ∂μ) +
      (∫ g, (f : G → ℂ) g * (R (gen ((1 : ℂ) ⊗ₜ[ℝ] X)) h : G → ℂ) g ∂μ) = 0
    simp only [rightRegularTestEnvelopingAction_ι_tmul, one_smul]
    rw [integral_groupDirectionalValue_mul μ X f.contMDiff h.contMDiff h.hasCompactSupport,
      neg_add_cancel]
  have hskew (Z : 𝔤ℂ) (f h : Test) :
      testHaarPairing μ (r Z f) h + testHaarPairing μ f (r Z h) = 0 := by
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      rw [show c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul, LinearMap.smul_apply, ← smul_add, hgen, smul_zero]
    | add X Y hX hY =>
      simp only [map_add, LinearMap.add_apply]
      rw [add_add_add_comm, hX, hY, add_zero]
  have htranspose := bilin_envelopingAction r r (testHaarPairing μ) hskew u f h
  change testHaarPairing μ f (liftTest r u h) = testHaarPairing μ (liftTest r (tr u) f) h at htranspose
  simpa only [hr] using htranspose

end HaarPairing

/-- For a central enveloping element, the right action on a smooth compact test is
the bilinear Haar transpose of the left action on a smooth compact test. -/
def HarishChandraCentralTestTranspositionStatement : Prop :=
  have := ‹BorelSpace G›;
  have := ‹T2Space G›;
  μ.IsMulRightInvariant → IsFiniteMeasureOnCompacts μ → HasInnerComplexAdjoint (G := G) I →
  ∀ (z : U), (∀ a, Commute z a) → ∀ (f h : Test),
    (∫ g, (R z f : G → ℂ) g * (h : G → ℂ) g ∂μ) =
      ∫ g, (f : G → ℂ) g * (L z h : G → ℂ) g ∂μ

theorem harishChandraCentralTestTransposition :
    HarishChandraCentralTestTranspositionStatement (E := E) μ := by
  intro hRight hFinite hInner z hz f h
  let := hRight
  let := hFinite
  rw [leftEnveloping_eq_rightEnveloping_transpose_of_central hInner z hz h]
  symm
  change testHaarPairing μ f (R (tr z) h) = testHaarPairing μ (R z f) h
  have hswap (p q : Test) : testHaarPairing μ p q = testHaarPairing μ q p := by
    change (∫ g, (p : G → ℂ) g * (q : G → ℂ) g ∂μ) =
      ∫ g, (q : G → ℂ) g * (p : G → ℂ) g ∂μ
    simp only [mul_comm]
  rw [hswap f, hswap (R z f)]
  exact (testHaarPairing_rightTranspose μ z h f).symm

end Langlands.Archimedean
