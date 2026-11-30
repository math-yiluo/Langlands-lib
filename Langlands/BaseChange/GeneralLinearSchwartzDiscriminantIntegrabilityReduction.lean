import Langlands.BaseChange.GeneralLinearSchwartzDiscriminantIntegrabilityStatement
import Langlands.BaseChange.GeneralLinearSchwartzOrbitalBoundStatement
import Langlands.BaseChange.OrdinaryWeylDiscriminantWindowLIntegral
import Langlands.BaseChange.WeylTorusHeight
import Langlands.BaseChange.WeylTorusHeightIntegrability
import Langlands.BaseChange.WeylTorusRepresentativeFiniteness
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation

/-! # Discriminant-weighted Schwartz integrability from normalized orbital bounds -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal ValuativeRel

namespace Langlands.BaseChange

open GroupScheme HarishChandraSchwartz JacquetLanglands QuotientIntegration

attribute [local instance] rationalWeightsTopology
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

private theorem rationalHeight_id_eq_matrixHeight
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [Nonempty (Fin n)] (g : GeneralLinear n F) :
    rationalHeight (F := F)
      (𝟙 (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))
      ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F).symm g) =
      matrixHeight F n g := by
  let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  let e := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
  let ρ : MatrixRepresentation X (Fin n) := 𝟙 X
  have hmatrix : ρ.rationalMatrix (e.symm g) = e (e.symm g) := by
    apply Units.ext
    ext i j
    rw [MatrixRepresentation.rationalMatrix_apply_apply,
      GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv_apply,
      GroupScheme.GeneralLinear.rationalPointsEquiv_apply_apply]
    have hid : e.symm g ≫ ρ.hom.hom = e.symm g := Category.comp_id _
    rw [hid]
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  have hentry (A : Matrix (Fin n) (Fin n) F) :
      HarishChandraSchwartz.entryNorm A = BaseChange.entryNorm F n A :=
    le_antisymm (HarishChandraSchwartz.entryNorm_le fun i j => le_entryNorm A i j)
      (BaseChange.entryNorm_le (HarishChandraSchwartz.entryNorm_nonneg _) fun i j =>
        norm_le_entryNorm A i j)
  change Real.log (HarishChandraSchwartz.glNorm
    (ρ.rationalMatrix (e.symm g))) = _
  rw [hmatrix, e.apply_symm_apply, HarishChandraSchwartz.glNorm, hentry, hentry, matrixHeight]

private theorem rpow_neg_le_of_height_le_add {a b C s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hs : 0 ≤ s) (h : a ≤ C + b) :
    (1 + b) ^ (-s) ≤ (1 + C) ^ s * (1 + a) ^ (-s) := by
  have ha' : 0 < 1 + a := by positivity
  have hb' : 0 < 1 + b := by positivity
  have hC' : 0 < 1 + C := by positivity
  have hprod : 1 + a ≤ (1 + C) * (1 + b) := by
    nlinarith only [h, mul_nonneg hC hb]
  have hp := Real.rpow_le_rpow_of_nonpos ha' hprod (neg_nonpos.mpr hs)
  rw [Real.mul_rpow hC'.le hb'.le, Real.rpow_neg hC'.le, ← div_eq_inv_mul] at hp
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hC' s)).mp hp |>.trans_eq (mul_comm _ _)

/-- The normalized orbital bound on the determinant window implies the integrability
of a discriminant-weighted positive Schwartz majorant on that window. -/
def GeneralLinearSchwartzDiscriminantIntegrabilityReductionStatement : Prop :=
  GeneralLinearSchwartzOrbitalBoundStatement.{u} →
    GeneralLinearSchwartzDiscriminantIntegrabilityStatement.{u}

theorem generalLinearSchwartzDiscriminantIntegrability_of_orbitalBound :
    GeneralLinearSchwartzDiscriminantIntegrabilityReductionStatement.{u} := by
  classical
  intro hOrb F _ _ _ _ _ n hn X K i ν₀ e hK hI _ _ μG _
  let G := GeneralLinear n F
  have : IsAffine X.X.left :=
    GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
  have : IsAffineHom X.X.hom :=
    GroupScheme.GeneralLinear.isAffineHom_groupScheme (Fin n) (CommRingCat.of F)
  have : Smooth X.X.hom := (isConnectedReductive_generalLinear F (Fin n)).smooth
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hKo : IsOpen (K : Set (rationalPoints X)) :=
    (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F
      (Fin n)).isOpen_integralPoints_localField
  obtain ⟨S, hS⟩ := WeylTorus.exists_representativeSet F n
  let : Fintype S := (WeylTorus.finite_of_isRepresentativeSet F n S hS).fintype
  choose μT hμT hμTR ν hν using fun T : S => T.val.exists_haar_compatible μG
  choose r C hr hC hOrbT using fun T : S => by
    have := hμT T
    have := hμTR T
    exact hOrb F n hn hK hI μG T.val (μT T) (ν T) (hν T)
  choose d hd using fun T : S => by
    have := hμT T
    exact T.val.exists_integrable_matrixHeight_rpow_neg hn (μT T)
  let R : ℝ := ∑ T : S, (r T + (d T : ℝ) + 1)
  let W := degreeWindow (determinantOrder F n) n 0
  let xi (g : G) := rationalXi hK hI (e.symm g)
  let H (g : G) := 1 + matrixHeight F n g
  let f (r : ℝ) (g : G) := xi g * H g ^ (-r)
  let w (g : G) := (Real.sqrt
    (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹
  have hxi : ∀ g, 0 ≤ xi g := fun g => (rationalXi_pos hKo hK hI (e.symm g)).le
  have hH (g : G) : 0 < H g := by
    dsimp only [H]
    have := matrixHeight_nonneg g
    positivity
  have hHc : Continuous H := by
    have heq : H = fun g => 1 + rationalHeight (F := F) (𝟙 X) (e.symm g) :=
      funext fun g => congrArg (1 + ·) (rationalHeight_id_eq_matrixHeight g).symm
    rw [heq]
    exact continuous_const.add ((continuous_rationalHeight (𝟙 X)).comp e.symm.continuous)
  have hf (r : ℝ) : Measurable (f r) :=
    ((continuous_rationalXi hKo hK hI).comp e.symm.continuous).measurable.mul
      (hHc.rpow_const fun g => Or.inl (hH g).ne').measurable
  have hw : Measurable w := (Real.continuous_sqrt.comp
    ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      continuous_weylDiscriminant)).measurable.inv
  have hw₀ (g : G) : 0 ≤ w g := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let φ (r : ℝ) (g : G) := ENNReal.ofReal (f r g)
  let WT (T : S) := {t : T.val.regularPoints | t.val.val ∈ W}
  have hterm (T : S) :
      (∫⁻ t in WT T, ENNReal.ofReal (Real.sqrt (T.val.discriminantWeight t : ℝ)) *
        (∫⁻ q, φ R (T.val.ordinaryOrbitMap (q, t)) ∂ν T)
          ∂(μT T).comap (Subtype.val : T.val.regularPoints → T.val.val)) < ∞ := by
    let s := R - r T
    have hR : r T + (d T : ℝ) + 1 ≤ R :=
      Finset.single_le_sum (f := fun U : S => r U + (d U : ℝ) + 1)
        (fun U _ => by have := hr U; positivity) (Finset.mem_univ T)
    have hs : (d T : ℝ) < s := by dsimp only [s]; linarith
    have hs₀ : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
    obtain ⟨B, hB, hheight⟩ := WeylTorus.exists_matrixHeight_le_conjugates F n T.val
    let k (t : T.val.val) := ENNReal.ofReal (H t.val ^ (-s))
    let A := ENNReal.ofReal ((1 + B) ^ s)
    have hcmp (t : T.val.regularPoints) (q : LeftQuotient T.val.val) :
        φ R (T.val.ordinaryOrbitMap (q, t)) ≤
          (A * k t.val) * φ (r T) (T.val.ordinaryOrbitMap (q, t)) := by
      let g := T.val.ordinaryOrbitMap (q, t)
      have h : matrixHeight F n t.val.val ≤ B + matrixHeight F n g := by
        change matrixHeight F n t.val.val ≤ B + matrixHeight F n (T.val.ordinaryOrbitMap (q, t))
        induction q using Quotient.inductionOn with
        | h x => exact hheight t.val x
      have hdecay := rpow_neg_le_of_height_le_add (matrixHeight_nonneg t.val.val)
        (matrixHeight_nonneg g) hB hs₀ h
      have hrpow : H g ^ (-R) = H g ^ (-r T) * H g ^ (-s) := by
        rw [← Real.rpow_add (hH g)]
        congr 1
        dsimp only [s]
        ring
      change ENNReal.ofReal (xi g * H g ^ (-R)) ≤
        (ENNReal.ofReal ((1 + B) ^ s) * ENNReal.ofReal (H t.val.val ^ (-s))) *
          ENNReal.ofReal (xi g * H g ^ (-r T))
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (hH t.val.val).le _)), hrpow]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc, mul_comm (_ * _) (xi g * H g ^ (-r T))]
      exact mul_le_mul_of_nonneg_left hdecay
        (mul_nonneg (hxi _) (Real.rpow_nonneg (hH _).le _))
    have hbound (t : T.val.regularPoints) (ht : t ∈ WT T) :
        ENNReal.ofReal (Real.sqrt (T.val.discriminantWeight t : ℝ)) *
          (∫⁻ q, φ R (T.val.ordinaryOrbitMap (q, t)) ∂ν T) ≤
          (A * ENNReal.ofReal (C T)) * k t.val := by
      have hq : (∫⁻ q, φ R (T.val.ordinaryOrbitMap (q, t)) ∂ν T) ≤
          ∫⁻ q, (A * k t.val) * φ (r T) (T.val.ordinaryOrbitMap (q, t)) ∂ν T :=
        lintegral_mono (hcmp t)
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)] at hq
      calc
        _ ≤ ENNReal.ofReal (Real.sqrt (T.val.discriminantWeight t : ℝ)) *
              ((A * k t.val) * (∫⁻ q, φ (r T) (T.val.ordinaryOrbitMap (q, t)) ∂ν T)) :=
            by gcongr
        _ = (A * k t.val) * (ENNReal.ofReal (Real.sqrt (T.val.discriminantWeight t : ℝ)) *
              (∫⁻ q, φ (r T) (T.val.ordinaryOrbitMap (q, t)) ∂ν T)) := by ac_rfl
        _ ≤ (A * k t.val) * ENNReal.ofReal (C T) := by
          gcongr
          exact hOrbT T t ht
        _ = _ := by ac_rfl
    have hreg : MeasurableSet T.val.regularPoints :=
      ((regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val).measurableSet
    have hWT : MeasurableSet (WT T) :=
      (isOpen_degreeWindow_determinantOrder F n 0).measurableSet.preimage
        (measurable_subtype_coe.comp measurable_subtype_coe)
    refine (setLIntegral_mono' hWT hbound).trans_lt ?_
    rw [setLIntegral_subtype hreg (WT T) (fun t => (A * ENNReal.ofReal (C T)) * k t)]
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    have hk : (∫⁻ t, k t ∂μT T) < ∞ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t =>
        Real.rpow_nonneg (hH (t : T.val.val).val).le _)).mp (hd T s hs).2
    have hA : A * ENNReal.ofReal (C T) < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [lintegral_const_mul' _ _ hA.ne]
    exact ENNReal.mul_lt_top hA hk
  refine ⟨R, ?_⟩
  have heq : (fun g : G => w g * (xi g *
      (1 + rationalHeight (F := F) (𝟙 X) (e.symm g)) ^ (-R))) =
      fun g => w g * f R g := by
    funext g
    exact congrArg (fun σ : ℝ => w g * (xi g * (1 + σ) ^ (-R)))
      (rationalHeight_id_eq_matrixHeight g)
  change IntegrableOn _ W μG
  rw [heq]
  refine ⟨(hw.mul (hf R)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => mul_nonneg (hw₀ g)
    (mul_nonneg (hxi g) (Real.rpow_nonneg (hH g).le _)))]
  simp_rw [ENNReal.ofReal_mul (hw₀ _)]
  rw [ordinaryWeylDiscriminantWindowLIntegral F n μG S hS μT ν hμT hμTR hν
    (φ R) (hf R).ennreal_ofReal 0, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun T _ =>
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr
      (by exact_mod_cast T.val.natCard_rationalWeylGroup_pos)) (hterm T)

end Langlands.BaseChange
