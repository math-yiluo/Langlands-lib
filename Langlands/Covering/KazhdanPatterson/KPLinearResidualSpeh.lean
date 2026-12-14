import Langlands.Covering.KazhdanPatterson.KPLinearResidualHecke
import Langlands.Covering.KazhdanPatterson.KPRankTwoSatakeMoments
import Langlands.Global.Factors.CuspidalNormPowerTwist
import Langlands.Global.AdeleQuotientCompactProof
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

open Langlands.Analysis RestrictedTensor

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

attribute [local instance] discreteHeckeLocalTopology discreteHeckeLocalTopologicalGroup
  discreteHeckeLocalMeasurable discreteHeckeLocalBorel discreteHeckeLocalHaar

variable (F : Type) [Field F] [NumberField F]
set_option hygiene false in
local notation "G₂" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
set_option hygiene false in
local notation "h₂" => isConnectedReductive_generalLinear F (Fin (1+1))
set_option hygiene false in
local notation "ρ" => canonicalL2RightAction F G₂ centralSplitTorusCharacter h₂
set_option hygiene false in
local notation "L₂" => Lp ℂ 2 (canonicalMeasure F G₂)

open _root_.Polynomial NumberField
variable (p : Global.FinitePlace F)
set_option hygiene false in
local notation "q" => CuspidalPairFunctionalEquation.residueCardinality p

/-- The two normalized parameters obtained by twisting a single parameter by
opposite half-powers of the adelic norm. -/
def kpSpehPair (z : ℂˣ) : RankTwoMoments.Pair := fun j =>
  (HeckeCharacter.normPower F (((2 : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))).finiteUniformizerValue p * z

private theorem pair_scalars (z : ℂˣ) :
    standardHeckeScalar (padicField p) (Eigenvalues.ofTuple (kpSpehPair F p z)) 1 =
      ((q : ℂ) + 1) * (z : ℂ) ∧
    standardHeckeScalar (padicField p) (Eigenvalues.ofTuple (kpSpehPair F p z)) 2 =
      (z : ℂ) ^ 2 := by
  have hq : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt (padicField p).canonicalTopologicalData.residueCardinality_gt_one
  have hp : (q : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt q : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq.le]; push_cast; rfl
  have hs : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have he : (Real.sqrt q : ℂ) ^ 2 = q := by exact_mod_cast Real.sq_sqrt hq.le
  have h₀ : (kpSpehPair F p z 0 : ℂ) = (Real.sqrt q : ℂ)⁻¹ * z := by
    rw [kpSpehPair, Units.val_mul, NormPowerTwist.finiteUniformizerValue_normPower]
    norm_num [show -(((2 : ℂ) + 1) / 2 - (0 + 1)) = -(1 / 2 : ℂ) by ring,
      Complex.cpow_neg, hp]
  have h₁ : (kpSpehPair F p z 1 : ℂ) = (Real.sqrt q : ℂ) * z := by
    rw [kpSpehPair, Units.val_mul, NormPowerTwist.finiteUniformizerValue_normPower]
    norm_num [show -(((2 : ℂ) + 1) / 2 - (1 + 1)) = (1 / 2 : ℂ) by ring,
      hp]
  constructor
  · simp [standardHeckeScalar, elementaryCoefficient, Eigenvalues.eulerPolynomial_ofTuple,
      Fin.prod_univ_two, mul_coeff_one, coeff_sub, coeff_one, h₀, h₁]
    have aux (a b t : ℂ) (ha : a ≠ 0) (hab : a ^ 2 = b) :
        a * (a⁻¹ * t + a * t) = (b + 1) * t := by
      linear_combination t * hab + t * mul_inv_cancel₀ ha
    exact aux _ _ _ hs he
  · have ht := RankTwoMoments.eval_D (padicField p) (kpSpehPair F p z)
    rw [RankTwoMoments.eval, RankTwoMoments.D, kpSatakeEvaluation_spec,
      RankTwoMoments.det, h₀, h₁] at ht
    rw [ht]; field_simp

set_option maxHeartbeats 800000 in
private theorem pair_maximal (V : Submodule ℂ L₂) (z : ℂˣ)
    (χ : SphericalHeckeAlgebra (padicField p) 1 →ₐ[ℂ] ℂ)
    (hχ : HasSphericalHeckeCharacterOn (canonicalL2LocalAction F 1 p) V χ)
    (he : ∀ i : Fin (1+2), χ (standardHeckeElement (padicField p) 1 i) =
      standardHeckeScalar (padicField p) (Eigenvalues.ofTuple (kpSpehPair F p z)) i) :
    KPHasMaximalFirstHecke F V p := by
  obtain ⟨h₁, ht⟩ := pair_scalars F p z
  refine ⟨χ, z, hχ, ?_, (he 1).trans h₁⟩
  obtain ⟨⟨x, hx, hne⟩, ha⟩ := hχ
  let σ := canonicalL2LocalAction F 1 p
  have hn : ∀ g y, ‖smoothPart σ g y‖ = ‖y‖ := fun g y =>
    norm_canonicalL2RightAction h₂
      (ofPlace F G₂ (.inr p) ((localGLEquiv F (1+1) (.inr p)).symm g)) y.val
  have hs := ha (standardHeckeElement (padicField p) 1 2) x hx
  rw [he, ht] at hs
  have heq : smoothPart σ (standardDiagonal (padicField p) 1 2) x.val = (z : ℂ) ^ 2 • x.val :=
    (standardHecke_cornerAction_last (padicField p) (smoothPart σ) (isSmooth_smoothPart σ) x).symm.trans
      (congrArg Subtype.val hs)
  have he' := hn (standardDiagonal (padicField p) 1 2) x.val
  rw [heq, norm_smul, norm_pow] at he'
  have hnx : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hne (Subtype.ext h))
  have hz : ‖(z : ℂ)‖ ^ 2 = 1 := mul_right_cancel₀ hnx (by rw [one_mul]; exact he')
  nlinarith [norm_nonneg (z : ℂ)]

/-- The Speh description of the noncuspidal discrete spectrum implies the
local commutator condition in rank two. -/
theorem kpRankTwoLocalResidual_of_speh (h : GeneralLinearResidualSpehHeckeDataStatement.{0}) :
    KPRankTwoLocalResidualStatement := by
  intro F _ _ G₂' h₂' V hV hnc
  let : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  obtain ⟨m, d, S, Q, hm, hd, _, hQ⟩ := h F 1 V hV hnc
  have hm' : m = 2 := by nlinarith
  subst m
  have hd' : d = 0 := by omega
  subst d
  apply kpLocalCommutatorsTrivial_of_maximal F hV Q.exceptional
  intro p hp
  obtain ⟨α, χ, hα, hχ, he⟩ := hQ p hp
  obtain ⟨z, hz⟩ := Eigenvalues.ofTuple_surjective 1 (Q.spectralSystem.eigenvalues p hp)
  have hpair : α = Eigenvalues.ofTuple (kpSpehPair F p (z 0)) := by
    apply Sym.ext
    rw [hα, ← hz, Fin.sum_univ_two]
    simp [Eigenvalues.ofTuple, Eigenvalues.scale, kpSpehPair, List.ofFn_succ]
    rfl
  rw [hpair] at he
  exact pair_maximal F p V (z 0) χ hχ he

end Langlands.KazhdanPatterson
