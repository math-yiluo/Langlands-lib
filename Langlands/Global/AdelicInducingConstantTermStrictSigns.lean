import Langlands.Global.AdelicRelativeExponentCoefficients
import Langlands.Global.AdelicExponentRayVanishing
import Langlands.Global.AdelicLeviSiegelDecay
import Langlands.Global.AdelicSiegelWeightedAverage
import Langlands.Global.AdelicSiegelHalfModulus
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof
import Langlands.Global.AdelicWeakConstantTermRestriction
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.AdelicWeakConstantTermChamberExtrapolation
import Langlands.Global.AdelicWeakConstantTermComponentExtraction

/-! # Strict signs for proper constant terms from inducing-form Siegel decay -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj NNReal Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  RepresentationGrowth AdelicSiegelFactors PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν

section Rays

variable {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "Torus" => intrinsicSubgroup F T₀
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "δ" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "σ" => fun a : Torus => 1 + Real.log (adelicHeight F G rho (aG a))
local notation "rootLog" => fun a : Torus => fun χ : characterLattice fam.T =>
  characterLog F T₀.toGrp a.val (j ≫ χ)
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν

private theorem rootLog_pow (a : Torus) (χ : characterLattice fam.T) (n : ℕ) :
    rootLog (a ^ n) χ = (n : ℝ) * rootLog a χ := by
  change dualEval F T₀.toGrp (j ≫ χ) (characterLog F T₀.toGrp (a ^ n).val) = _
  rw [SubgroupClass.coe_pow, characterLog_pow, map_nsmul, nsmul_eq_mul]
  rfl

set_option maxHeartbeats 1000000 in
private theorem tendsto_siegelHeight_pow (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {a : Torus} {χ : characterLattice fam.T} (hχ : 0 < rootLog a χ) :
    Tendsto (fun n : ℕ => σ (a ^ n)) atTop atTop := by
  obtain ⟨C, e, hC, he, hCbound⟩ := exists_abs_characterLog_le (fam.i ≫ rho) hN
    (IsClosedSubgroup.comp fam.maximalSplit.isSplitSubtorus.2 hrho) χ
  let M : ℝ := C + e + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hbound (x : Torus) : rootLog x χ ≤ M * σ x := by
    let t := map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) x.val
    have hlog : rootLog x χ = characterLog F fam.T.toGrp t χ := characterLog_comp j χ x.val
    have hheight : adelicHeight F fam.T.toGrp (fam.i ≫ rho) t = adelicHeight F G rho (aG x) := by
      rw [← adelicHeight_map_eq_adelicHeight_comp, ← map_comp_apply_of_hom]
      rfl
    have hs : 1 ≤ σ x := le_add_of_nonneg_right
      (Real.log_nonneg (one_le_adelicHeight F G rho hN (aG x)))
    calc
      _ ≤ |characterLog F fam.T.toGrp t χ| := hlog.trans_le (le_abs_self _)
      _ ≤ C + e * Real.log (adelicHeight F G rho (aG x)) := by simpa only [hheight] using hCbound t
      _ ≤ (C + e) * σ x := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right hC hs)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) he)
      _ ≤ M * σ x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hs)
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) * rootLog a χ / M)
  · intro n
    apply (div_le_iff₀ hM).mpr
    rw [mul_comm _ M, ← fam.rootLog_pow j a χ n]
    exact hbound (a ^ n)
  · exact (tendsto_div_const_atTop_of_pos hM).mpr
      ((tendsto_mul_const_atTop_of_pos hχ).mpr tendsto_natCast_atTop_atTop)

set_option maxHeartbeats 1300000 in
private theorem tendsto_normalizedConstantTerm_on_leviRay
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {I Q : Idx} {φ : A → ℂ} (hφ : Continuous φ)
    (hinv : ∀ u ∈ rationalImage F (fam.iU Q ≫ fam.p Q), ∀ g, φ (u * g) = φ g)
    (hDecay : fam.HasSiegelLogDecayAlongLevi j rho I φ)
    (a : Torus) (ha : ∀ n : ℕ, a ^ n ∈ chamber 1)
    (hout : ∀ n : ℕ, ∀ β ∈ Δ \ I.val, rootLog (a ^ n) β ≤ 0)
    (hpos : ∃ χ, 0 < rootLog a χ) (g : A) :
    Tendsto (fun n : ℕ => fam.constantTerm Q φ (aG (a ^ n) * g) / (Real.sqrt (δ (a ^ n)) : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨Ω, hΩ, hAvg⟩ := fam.exists_compact_siegelRightFactors_constantTerm j rho hsetup hrho Q 1 {g}
    isCompact_singleton
  obtain ⟨C, -, hBound⟩ := hDecay 1 Ω hΩ 0 le_rfl 1
  have hExists (x : Torus) : ∃ B : ℝ, ∀ w ∈ Ω, ‖φ (aG x * w)‖ ≤ B :=
    hΩ.exists_bound_of_continuousOn (hφ.comp (continuous_const.mul continuous_id)).continuousOn
  choose B hB using hExists
  classical
  let bound (x : Torus) : ℝ :=
    if ∀ β ∈ Δ \ I.val, rootLog x β ≤ 0 then C * Real.sqrt (δ x) / σ x else B x
  have hσ (x : Torus) : 0 < σ x := zero_lt_one.trans_le
    (le_add_of_nonneg_right (Real.log_nonneg (one_le_adelicHeight F G rho hN (aG x))))
  have hMaj : ∀ x ∈ chamber 1, ∀ w ∈ Ω, ‖φ (aG x * w)‖ ≤ bound x := by
    intro x hx w hw
    by_cases h : ∀ β ∈ Δ \ I.val, rootLog x β ≤ 0
    · simpa only [bound, ite_eq_left h, le_div_iff₀ (hσ x), pow_one] using hBound x hx h w hw
    · simpa only [bound, ite_eq_right h] using hB x w hw
  obtain ⟨χ, hχ⟩ := hpos
  have hAtTop := fam.tendsto_siegelHeight_pow j rho hN hrho hχ
  have hUpper : Tendsto (fun n : ℕ => C * (σ (a ^ n))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hAtTop).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => norm_nonneg _) (fun n => ?_)
  have hD : 0 < Real.sqrt (δ (a ^ n)) := Real.sqrt_pos.mpr (siegelModulus_pos fam.i fam.ν j _)
  have h := hAvg φ hinv bound hMaj (a ^ n) (ha n) g (Set.mem_singleton g)
  rw [show bound (a ^ n) = C * Real.sqrt (δ (a ^ n)) / σ (a ^ n) from ite_eq_left (hout n)] at h
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
  exact (div_le_iff₀ hD).mpr (h.trans_eq (by rw [div_eq_mul_inv]; ring))

omit j rho in
private theorem hasExponent_zero_of_splitEquivariant (I : Idx) {φ : A → ℂ}
    (hφ : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ) :
    fam.HasExponent I 0 φ := by
  refine ⟨0, fun g => ⟨fun _ => φ g, ?_, ?_⟩⟩
  · have hone : (1 : RealCharacterDual F (fam.P I) → ℂ) ∈ polynomialFunctions _ 0 :=
      Submodule.subset_span ⟨0, le_rfl, Fin.elim0, by funext y; simp⟩
    simpa only [Pi.smul_def, Pi.one_def, smul_eq_mul, mul_one] using
      Submodule.smul_mem (polynomialFunctions _ 0) (φ g) hone
  · intro b hb
    obtain ⟨a, ha, heq⟩ := hb
    let z := map F (fam.A I).toGrp (fam.M I) (fam.a I) a
    have hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M I) := by
      rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup (fam.isCompatible I).splitComponent]
      exact ⟨a, ha, rfl⟩
    have hb : map F (fam.M I) (fam.P I) (fam.l I) z = b := by
      rw [← map_comp_apply_of_hom]
      exact heq
    have h := hφ z hz g
    rw [hb] at h
    simp only [normalizedAction, h, neg_zero,
      InducedInnerProductIntegrable.parameterPower_zero, mul_one]
    rw [← mul_assoc, ← parameterPower_add, neg_add_cancel, InducedInnerProductIntegrable.parameterPower_zero, one_mul]

set_option maxHeartbeats 2000000 in
private theorem hasNegativeRelativeExponentCoefficients_of_siegelDecay
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {I Q : Idx} (hQI : Q ≤ I) [Fintype (fam.OmittedLeviSimpleRoot I Q)]
    {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom} {Kinf : Subgroup (InfiniteAdelicGroupPoints F G)}
    {φ : A → ℂ} (hφ : fam.IsAutomorphicOn hsmooth Kinf rho I φ)
    (hequiv : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    (hDecay : fam.HasSiegelLogDecayAlongLevi j rho I φ)
    {s : Finset (ComplexCharacterParameter F (fam.P Q))} {c : ComplexCharacterParameter F (fam.P Q) → A → ℂ}
    (hDec : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho Q (fam.constantTerm Q φ) s c)
    {mu : ComplexCharacterParameter F (fam.P Q)} (hmu : mu ∈ s) (hnonzero : c mu ≠ 0) :
    fam.HasNegativeRelativeExponentCoefficients I Q mu := by
  classical
  have hrad : fam.IsRadicalInvariant I φ := by
    intro u g
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp u.property
    exact hφ.1 _ (Subgroup.mem_sup_left ⟨w, hw⟩) g
  have hint : fam.HasIntegrableConstantTerm Q φ :=
    fun g => fam.integrable_constantTermIntegrand_of_le I Q hQI hφ.2.1.1 hφ.1 g
  have hunit (a : fam.positiveSplitComponent I) (b : fam.positiveSplitComponent Q)
      (hab : map F (fam.P Q) G (fam.p Q) b.val = map F (fam.P I) G (fam.p I) a.val) :
      ‖parameterPower F (fam.P Q) mu b.val‖ = 1 := by
    have h := fam.exponent_value_eq_of_constantTerm hQI (fam.hasExponent_zero_of_splitEquivariant I hequiv)
      hrad hint hDec.sum_eq hDec.exponent hmu hnonzero a b hab
    rw [parameterPower_add, zero_add] at h
    change parameterPower F (fam.P Q) mu b.val * fam.halfModulus Q b.val = fam.halfModulus I a.val at h
    rw [standardNestedHalfModulusCompatibility F G fam Q I hQI a b hab] at h
    have h' : parameterPower F (fam.P Q) mu b.val * fam.halfModulus I a.val =
        1 * fam.halfModulus I a.val := by simpa only [one_mul] using h
    rw [mul_right_cancel₀ (show fam.halfModulus I a.val ≠ 0 from Complex.exp_ne_zero _) h', norm_one]
  obtain ⟨r, hoff, hpos, hch, hsplit⟩ := fam.exists_siegelFundamentalRays j hsetup
  choose b hb using fun α : fam.OmittedLeviSimpleRoot I Q => hsplit Q α.val α.property.2
  refine fam.relativeExponentCoefficientsOfRays I Q hQI T₀ j r hoff hpos mu hunit b hb (fun α => ?_)
  have hinv : ∀ u ∈ rationalImage F (fam.iU Q ≫ fam.p Q), ∀ g, φ (u * g) = φ g := by
    have hle : SubgroupFunctor.range (fam.iU Q ≫ fam.p Q) ≤ SubgroupFunctor.range (fam.p I) :=
      (SubgroupFunctor.range_comp_le _ _).trans ((fam.le_iff_range_le Q I).mp hQI)
    let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
    have hcomp := SubgroupFunctor.rangeFactor_comp (fam.iU Q ≫ fam.p Q) (fam.p I) hle
    rw [← hcomp]
    exact fun u hu g => hφ.1 u ((rationalImage_comp_le _ _).trans (rationalImage_le_parabolicQuotientSubgroup _ _ _
      (fam.isCompatible I).levi (fam.isUnipotentRadical I)) hu) g
  apply fam.normalizedExponentRayVanishing Q (b α) (fam.constantTerm Q φ) s c hDec.sum_eq hDec.exponent
      _ mu hmu hnonzero
  intro g
  have hOut (n : ℕ) (β : characterLattice fam.T) (hβ : β ∈ Δ \ I.val) :
      rootLog (r α.val ^ n) β ≤ 0 := by
    rw [fam.rootLog_pow j]
    have hz := hoff α.val ⟨β, hβ.1⟩ (fun h => hβ.2 (by
      have he : β = α.val.val := congrArg (fun (w : Δ) => w.val) h
      rw [he]
      exact α.property.1))
    change (n : ℝ) * (characterLog F T₀.toGrp (r α.val).val (j ≫ β)) ≤ 0
    rw [hz, mul_zero]
  have hlim := fam.tendsto_normalizedConstantTerm_on_leviRay j rho hsetup hN hrho hφ.2.1.1 hinv
    hDecay (r α.val) (hch α.val) hOut ⟨α.val.val, hpos α.val⟩ g
  have hPow (n : ℕ) : map F (fam.P Q) G (fam.p Q) (b α).val ^ n = aG (r α.val ^ n) := by
    rw [hb α, map_pow]
  have hHalfPow (n : ℕ) : fam.halfModulus Q (b α).val ^ n = (Real.sqrt (δ (r α.val ^ n)) : ℂ) := by
    change parameterPower F (fam.P Q) (halfModulusParameter F (fam.P Q)) (b α).val ^ n = _
    rw [← parameterPower_pow]
    exact fam.halfModulus_eq_siegelSqrt_of_positiveSplitComponent standardNestedHalfModulusCompatibility
      hsetup Q (r α.val ^ n) (b α ^ n) (by rw [SubgroupClass.coe_pow, map_pow, hPow])
  simpa only [hPow, inv_pow, hHalfPow, div_eq_mul_inv, mul_comm] using hlim

end Rays

/-- Let `Q ≤ I` be standard indices, with a Siegel setup `(T₀, j)` and a closed matrix
representation `rho` of positive size. Let `φ` be automorphic on `U_I(𝔸) M_I(F) \ G(𝔸)`,
equivariant under the split component of `M_I` by the half modulus of `P_I`, and of rapid
logarithmic decay relative to the square root of the Siegel modulus on the ambient chamber
where the logarithms of the simple roots outside `I` are bounded above. Then every nonzero
component of an automorphic exponent decomposition of the constant term of `φ` along `P_Q`
has strictly negative relative simple-root coefficients on the simple roots in `I \ Q`. -/
def InducingConstantTermStrictSignsStatement : Prop :=
  ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ fam.T),
    IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
  ∀ {N : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
  ∀ (I Q : Idx), Q ≤ I → ∀ [Fintype (fam.OmittedLeviSimpleRoot I Q)]
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (φ : A → ℂ),
    fam.IsAutomorphicOn hsmooth Kinf rho I φ →
    IsSplitComponentEquivariant (fam.p I) (fam.l I) φ →
    fam.HasSiegelLogDecayAlongLevi j rho I φ →
    ∀ (s : Finset (ComplexCharacterParameter F (fam.P Q)))
      (c : ComplexCharacterParameter F (fam.P Q) → A → ℂ),
    fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho Q (fam.constantTerm Q φ) s c →
    ∀ mu ∈ s, c mu ≠ 0 → fam.HasNegativeRelativeExponentCoefficients I Q mu

theorem inducingConstantTermStrictSigns : fam.InducingConstantTermStrictSignsStatement := by
  intro T₀ j hsetup N rho hN hrho I Q hQI _ d hsmooth Kinf φ hφ hequiv hDecay s c hDec mu hmu hnonzero
  exact fam.hasNegativeRelativeExponentCoefficients_of_siegelDecay j rho hsetup hN hrho hQI hφ hequiv
    hDecay hDec hmu hnonzero

end Langlands.Global.StandardParabolicFamily
