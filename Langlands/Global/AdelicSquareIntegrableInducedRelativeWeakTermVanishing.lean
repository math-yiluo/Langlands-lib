import Langlands.Global.AdelicLeviSiegelChamberGrowth
import Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayReduction
import Langlands.Global.AdelicNormOneSiegelRayTail
import Langlands.Global.AdelicNormOneLeviSquareDensity
import Langlands.Global.AdelicSquareIntegrableInducedSiegelGrowth
import Langlands.Global.AdelicNormalizedRayStrictExponents
import Langlands.Global.AdelicRelativeMaximalRemainder
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction

/-! # Relative weak constant terms of square-integrable inducing forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions InducedInnerProductIntegrable RepresentationGrowth
open InfiniteAdelicGroupPoints (smoothModel)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "M₁" => normOneSubgroup F M
local notation "incl" => fam.l J ≫ fam.p J
local notation "mG" => map F M G incl

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private theorem characterLog_eval_intrinsic_pow {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (x : intrinsicSubgroup F T) (χ : characterLattice T) (n : ℕ) :
    characterLog F T.toGrp (x ^ n).val χ = (n : ℝ) * characterLog F T.toGrp x.val χ := by
  change dualEval F T.toGrp χ (characterLog F T.toGrp (x ^ n).val) = _
  rw [SubgroupClass.coe_pow, characterLog_pow, map_nsmul, nsmul_eq_mul]
  rfl

variable {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)

local notation "Torus" => intrinsicSubgroup F T₀
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "δG" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "H" => adelicHeight F G rho

set_option maxHeartbeats 1200000 in
/-- Local square integral control on translated compact subsets of the norm-one Levi
implies pointwise vanishing after half-modulus normalization along a relative positive ray. -/
theorem tendsto_normalizedSiegelRay_of_localLeviSquareBound
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) {φ : A → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J) φ)
    (r : Torus) (hr : ∀ n : ℕ, r ^ n ∈ chamber 1)
    (α : J.val) (hα : 0 < characterLog F T₀.toGrp r.val (j ≫ α.val)) (g : A)
    {S : Set M₁} (hS : IsCompact S) (C : ℝ≥0)
    (hLocal : ∀ m : M₁, ‖φ (mG m.val * g)‖ₑ ^ 2 ≤ (C : ℝ≥0∞) *
      ∫⁻ s in S, fam.normOneLeviSquareDensity J hKc φ (m * s) ∂(Measure.haar : Measure M₁)) :
    Tendsto (fun n : ℕ => φ (aG (r ^ n) * g) / (Real.sqrt (δG (r ^ n)) : ℂ)) atTop (𝓝 0) := by
  have hM := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (fam.M J).X.hom := hM.isAffineHom
  obtain ⟨T₁, jM, hsetupM⟩ := fam.exists_leviSiegelAlgebraicSetup J
  let aM := positiveMap F M fam.T (fam.torus J) T₁ jM
  let aM₁ := hsetupM.positiveNormOneMap F M fam.T (fam.torus J) fam.ν T₁ jM
  let δM := siegelModulus F M fam.T (fam.torus J) fam.ν T₁ jM
  let rhoM := rho.restrict incl
  have hrhoM : IsClosedSubgroup rhoM := (fam.isClosedSubgroup_levi J).comp hrho
  obtain ⟨s, u, b, hu, hG, hLog, hδ⟩ := fam.exists_leviSplitDecomposition j J jM hsetup hsetupM r
  have hRoots := fam.simpleRelativeRoots_torus_eq J
  let αM : simpleRelativeRoots (fam.torus J) fam.ν := ⟨α.val, hRoots.symm ▸ α.property⟩
  have hαM : 0 < characterLog F T₁.toGrp b.val (jM ≫ αM.val) :=
    hα.trans_eq (hLog α.val α.property).symm
  have hrM (n : ℕ) : b ^ n ∈ weakSimpleRootChamber F T₁ fam.T jM M (fam.torus J) fam.ν 1 := by
    apply (mem_weakSimpleRootChamber_iff_log F T₁ fam.T jM M (fam.torus J) fam.ν 1 _).mpr
    intro β hβ
    have hβJ := hRoots ▸ hβ
    have hPow := (characterLog_eval_intrinsic_pow b (jM ≫ β) n).trans
      ((congrArg (fun x : ℝ => (n : ℝ) * x) (hLog β hβJ)).trans
        (characterLog_eval_intrinsic_pow r (j ≫ β) n).symm)
    have hCh := (mem_weakSimpleRootChamber_iff_log F T₀ fam.T j G fam.i fam.ν 1 _).mp (hr n) β
      (J.property hβJ)
    exact hCh.trans_eq hPow.symm
  obtain ⟨hMeas, hInv, hI⟩ := fam.normOneLeviSquareDensity_properties J hKc rho hsmooth hcalc hφ
  have hTail := normOneSiegelRayTail rhoM hsetupM hM hN hrhoM b hrM ⟨αM, hαM⟩
    _ hMeas hInv hI S hS
  let ray (n : ℕ) := φ (mG (aM₁ (b ^ n)).val * g) / (Real.sqrt (δM (b ^ n)) : ℂ)
  have hPos (n : ℕ) : 0 < δM (b ^ n) := siegelModulus_pos (fam.torus J) fam.ν jM _
  have hBound (n : ℕ) : ‖ray n‖ₑ ^ 2 ≤ (C : ℝ≥0∞) *
      ((∫⁻ s in S, fam.normOneLeviSquareDensity J hKc φ (aM₁ (b ^ n) * s)
        ∂(Measure.haar : Measure M₁)) / ENNReal.ofReal (δM (b ^ n))) := by
    dsimp only [ray]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hPos n).le,
      ENNReal.ofReal_div_of_pos (hPos n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_left (hLocal (aM₁ (b ^ n))) _
  have hh := ENNReal.Tendsto.const_mul hTail (Or.inr (ENNReal.coe_ne_top (r := C)))
  have hSq : Tendsto (fun n => ‖ray n‖ₑ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hh) (fun _ => zero_le) hBound
  have hReal : Tendsto (fun n => ‖ray n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hSq
  have hRay : Tendsto ray atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hReal
  have hδOne {T₂ : CommGroupScheme (Spec (CommRingCat.of F))} {L : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom L.X.hom] [LocallyOfFiniteType L.X.hom]
      (iL : fam.T.toGrp ⟶ L) (jL : T₂ ⟶ fam.T) : siegelModulus F L fam.T iL fam.ν T₂ jL 1 = 1 := by
    unfold siegelModulus
    refine finprod_mem_of_eqOn_one fun β _ => ?_
    rw [normCharacter_pullback, OneMemClass.coe_one, map_one, map_one]
    simp
  have hMod := fam.halfModulus_eq_siegelSqrt_of_positiveSplitComponent standardNestedHalfModulusCompatibility
    hsetup J s u hu
  have hSqrt : (Real.sqrt (δG r) : ℂ) = fam.halfModulus J u.val * (Real.sqrt (δM b) : ℂ) := by
    rw [hδ, Real.sqrt_mul (siegelModulus_pos fam.i fam.ν j s).le, Complex.ofReal_mul, ← hMod]
  have hTP (n : ℕ) : (Real.sqrt (δG (r ^ n)) : ℂ) =
      fam.halfModulus J u.val ^ n * (Real.sqrt (δM (b ^ n)) : ℂ) := by
    have hG' := sqrt_siegelModulus_pow_mul fam.i fam.ν j fam.maximalSplit.isSplitSubtorus.1 r 1 n
    have hM' := sqrt_siegelModulus_pow_mul (fam.torus J) fam.ν jM fam.maximalSplit.isSplitSubtorus.1 b 1 n
    rw [mul_one, hδOne, Real.sqrt_one, mul_one] at hG' hM'
    rw [hG', Complex.ofReal_pow, hSqrt, mul_pow, ← Complex.ofReal_pow, ← hM']
  have hPt (n : ℕ) : φ (aG (r ^ n) * g) =
      fam.halfModulus J u.val ^ n * φ (mG (aM₁ (b ^ n)).val * g) := by
    have hcomm : Commute (aG s) (mG (aM b)) := by
      have he : aG (s⁻¹ * r) = mG (aM b) := by
        rw [map_mul, map_inv, hG, inv_mul_cancel_left]
      rw [← he]
      exact (Commute.all s (s⁻¹ * r)).map aG
    have hpow : aG (r ^ n) = map F P G (fam.p J) (u ^ n).val * mG (aM₁ (b ^ n)).val := by
      rw [map_pow, hG, hcomm.mul_pow, SubgroupClass.coe_pow, map_pow, hu,
        IsSiegelAlgebraicSetup.positiveNormOneMap_val, map_pow, map_pow]
    have he := congrFun (fam.splitComponentRepresentation_eq_of_isSplitComponentEquivariant J hφ.2.1 (u ^ n))
      (mG (aM₁ (b ^ n)).val * g)
    change φ (map F P G (fam.p J) (u ^ n).val * (mG (aM₁ (b ^ n)).val * g)) =
      parameterPower F P (0 + halfModulusParameter F P) (u ^ n).val * φ (mG (aM₁ (b ^ n)).val * g) at he
    rw [hpow, mul_assoc, he, zero_add, SubgroupClass.coe_pow, parameterPower_pow]
    rfl
  have hEq (n : ℕ) : φ (aG (r ^ n) * g) / (Real.sqrt (δG (r ^ n)) : ℂ) = ray n := by
    rw [hPt, hTP]
    dsimp only [ray]
    have hnon : fam.halfModulus J u.val ≠ 0 := Complex.exp_ne_zero _
    exact mul_div_mul_left _ _ (pow_ne_zero _ hnon)
  simpa only [hEq] using hRay

private theorem tendsto_normalizedSiegelRay_of_rootDecay
    (hN : 0 < N) (r : Torus) (α : characterLattice fam.T)
    (hα : 0 < characterLog F T₀.toGrp r.val (j ≫ α)) (f : A → ℂ) (g : A)
    (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ n : ℕ, ‖f (aG (r ^ n) * g)‖ ≤
      C * Real.sqrt (δG (r ^ n)) * (1 + Real.log (H (aG (r ^ n)))) ^ m *
        relativeCharacterDecay j α (r ^ n)) :
    Tendsto (fun n : ℕ => f (aG (r ^ n) * g) / (Real.sqrt (δG (r ^ n)) : ℂ))
      atTop (𝓝 0) := by
  let e := characterLog F T₀.toGrp r.val (j ≫ α)
  let D := (Module.finrank ℚ F : ℝ)
  let q := Real.exp (e * (-1 / D))
  have hD : 0 < D := Nat.cast_pos.mpr Module.finrank_pos
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hα (div_neg_of_neg_of_pos (by norm_num) hD))
  have hDecay (n : ℕ) : relativeCharacterDecay j α (r ^ n) = q ^ n := by
    have hx : 0 < ((normCharacter F T₀ (j ≫ α) (r ^ n).val : ℝ≥0) : ℝ) := by
      exact_mod_cast (normCharacter F T₀ (j ≫ α) (r ^ n).val).ne_zero.bot_lt
    rw [relativeCharacterDecay, Real.rpow_def_of_pos hx,
      normCharacter_apply, ← characterLog_eq_log_characterValue, characterLog_eval_intrinsic_pow]
    change Real.exp ((n * e) * (-1 / D)) = q ^ n
    rw [mul_assoc, Real.exp_nat_mul]
  let L := 1 + 2 * Real.log (H 1) + Real.log (H (aG r))
  have hLog (x : A) : 0 ≤ Real.log (H x) := Real.log_nonneg (one_le_adelicHeight F G rho hN x)
  have hL : 0 ≤ L := by
    dsimp only [L]
    linarith [hLog 1, hLog (aG r)]
  have hUpper : Tendsto (fun n : ℕ => (C * L ^ m) * ((n : ℝ) ^ m * q ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one m (Real.exp_pos _).le hq).const_mul (C * L ^ m)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hHeight := fam.log_adelicHeight_ray_shift_le j rho hN r 1 n
  rw [mul_one, map_one] at hHeight
  have hPoly : 1 + Real.log (H (aG (r ^ n))) ≤ L * n := by
    dsimp only [L]
    nlinarith [mul_nonneg (hLog 1) (sub_nonneg.mpr hn')]
  have hδpos : 0 < Real.sqrt (δG (r ^ n)) := Real.sqrt_pos.mpr (siegelModulus_pos fam.i fam.ν j _)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδpos.le]
  apply (div_le_iff₀ hδpos).mpr
  calc
    _ ≤ C * Real.sqrt (δG (r ^ n)) * (1 + Real.log (H (aG (r ^ n)))) ^ m * q ^ n := by
      rw [← hDecay]
      exact hBound n
    _ ≤ C * Real.sqrt (δG (r ^ n)) * (L * n) ^ m * q ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hLog (aG (r ^ n))]) hPoly m)
          (mul_nonneg hC hδpos.le)) (pow_nonneg (Real.exp_pos _).le _)
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1600000 in
private theorem relativeWeakTermVanishing_of_localSquareAndChamberGrowth
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hKmax : IsMaximalCompactSubgroup F G K) (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (hrho : IsClosedSubgroup rho) {φ : A → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p J) (fam.iU J) (fam.l J) φ)
    (hLocal : ∀ g : A, ∃ (S : Set M₁) (C : ℝ≥0), IsCompact S ∧
      ∀ m : M₁, ‖φ (mG m.val * g)‖ₑ ^ 2 ≤ (C : ℝ≥0∞) *
        ∫⁻ s in S, fam.normOneLeviSquareDensity J hKc φ (m * s) ∂(Measure.haar : Measure M₁))
    (hGrowth : ∀ X : smoothModel F d,
      fam.HasSiegelChamberGrowth j rho (adelicDirectionalValue hsmooth X φ)) :
    ∀ α ∈ J.val, fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom)
      rho (fam.removeSimpleRoot J α) φ 0 := by
  classical
  intro α hα
  let Q := fam.removeSimpleRoot J α
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let β : simpleRelativeRoots fam.i fam.ν := ⟨α, J.property hα⟩
  obtain ⟨r, _, hPos, hCh, hSplit⟩ := fam.exists_siegelFundamentalRays j hsetup
  obtain ⟨b, hb⟩ := hSplit Q β (fun h => h.2.2 rfl)
  have hbPow (n : ℕ) : (map F (fam.P Q) G (fam.p Q) b.val) ^ n = aG (r β ^ n) := by
    rw [map_pow, hb]
  have hHalfPow (n : ℕ) : fam.halfModulus Q b.val ^ n = (Real.sqrt (δG (r β ^ n)) : ℂ) := by
    change parameterPower F (fam.P Q) (halfModulusParameter F (fam.P Q)) b.val ^ n = _
    rw [← parameterPower_pow]
    exact fam.halfModulus_eq_siegelSqrt_of_positiveSplitComponent standardNestedHalfModulusCompatibility
      hsetup Q (r β ^ n) (b ^ n) (by rw [SubgroupClass.coe_pow, map_pow]; exact hbPow n)
  have hLim (g : A) :
      Tendsto (fun n : ℕ => fam.constantTerm Q φ (aG (r β ^ n) * g) /
        (Real.sqrt (δG (r β ^ n)) : ℂ)) atTop (𝓝 0) := by
    obtain ⟨S, C, hS, hB⟩ := hLocal g
    have hForm := fam.tendsto_normalizedSiegelRay_of_localLeviSquareBound J hKc rho hsmooth hcalc
      j hsetup hN hrho hφ (r β) (hCh β) ⟨α, hα⟩ (hPos β) g hS C hB
    obtain ⟨m, E, hE, hRem⟩ := relativeMaximalRemainderDecay F G fam Kinf rho hsmooth hN
      hrho J φ hφ.1 T₀ j hsetup hGrowth ⟨α, hα⟩ 1 {g} isCompact_singleton
    have hR := tendsto_normalizedSiegelRay_of_rootDecay fam rho j hN (r β) α (hPos β)
      (φ - fam.constantTerm Q φ) g m E hE (fun n =>
        (hRem _ (hCh β n) g (Set.mem_singleton g)).trans_eq (by ring))
    simpa only [Pi.sub_apply, ← sub_div, sub_sub_cancel, sub_self] using hForm.sub hR
  have hAuto := constantTermAutomorphy F G fam Kinf
    rho hsmooth hrho J Q (fam.removeSimpleRoot_lt J hα).le φ hφ.1
  have hHC := parabolicHarishChandraFiniteness_of_arithmetic_and_center
    (arithmeticHarishChandraFiniteness_of_leviCenterRestriction parabolicLeviCenterRestriction)
    parabolicLeviCenterRestriction
  obtain ⟨s, c, hdec⟩ := adelicNormalizedExponentDecompositionReduction hHC
    F G fam.connectedReductive K rho hsmooth hKmax hrho fam hK Q (fam.constantTerm Q φ) hAuto
  have hStrict := fam.normalizedRayStrictExponents Q b s c hdec.exponent (fun g => by
    simpa only [← hdec.sum_eq, hbPow, hHalfPow] using hLim g)
  refine ⟨s, c, hdec, ?_⟩
  symm
  unfold unitaryExponentSum
  refine Finset.sum_eq_zero fun lam hlam => ?_
  obtain ⟨hlam, hunit⟩ := Finset.mem_filter.mp hlam
  by_contra hne
  have hNorm : ‖parameterPower F (fam.P Q) lam b.val‖ = 1 := by
    rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, hunit, map_zero,
      LinearMap.zero_apply, Real.exp_zero]
  exact (lt_irrefl 1) (hNorm ▸ hStrict lam hlam hne)

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions AdelicSiegelFactors
open InfiniteAdelicGroupPoints (smoothModel)

/-- A square-integrable inducing form has zero weak constant term along each
maximal proper parabolic of its inducing Levi. -/
def SquareIntegrableInducedFormRelativeWeakTermVanishingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → 0 < N →
    ∀ (fam : StandardParabolicFamily F G) (hK : IsIwasawaCompact (fam.p fam.bot) K)
      (J : StandardIndex F G fam.i fam.ν) (φ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p J) (fam.iU J) (fam.l J) φ →
    ∀ α ∈ J.val, fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom)
      rho (fam.removeSimpleRoot J α) φ 0

set_option maxHeartbeats 1200000 in
/-- The local square estimate and first-derivative chamber growth imply vanishing
of each relative maximal weak term by the normalized split ray argument. -/
theorem squareIntegrableInducedFormRelativeWeakTermVanishing :
    SquareIntegrableInducedFormRelativeWeakTermVanishingStatement := by
  intro F _ _ G _ _ _ _ K N d rho hsmooth hcalc hKmax hrho hN fam hK J φ hφ
  obtain ⟨T₀, j, hsetup⟩ := exists_isSiegelAlgebraicSetup fam.connectedReductive fam.i
    fam.maximalSplit fam.ν fam.generic
  refine fam.relativeWeakTermVanishing_of_localSquareAndChamberGrowth J hK.isCompact rho
    hsmooth hcalc j hsetup hN hKmax hK hrho hφ ?_ ?_
  · intro g
    obtain ⟨S, C, hS, hBound⟩ :=
      fam.normOneLeviLocalDerivative J hK rho hsmooth hcalc hKmax φ hφ [] {g} isCompact_singleton
    exact ⟨S, C, hS, fun m => by
      simpa only [adelicIteratedDirectionalValue_nil] using hBound m g (Set.mem_singleton g)⟩
  · intro X
    simpa only [adelicIteratedDirectionalValue_cons, adelicIteratedDirectionalValue_nil] using
      squareIntegrableInducedFormSiegelGrowth F G K rho hsmooth hcalc hKmax fam hK J φ hφ T₀ j hsetup [X]

end Langlands.Global
