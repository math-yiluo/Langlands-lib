import Langlands.Global.AdelicNormOneSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicNormOneSiegelDominatedIntegrability
import Langlands.Global.AdelicSiegelPointTorusFactor
import Langlands.Global.AdelicNormOneCuspidalPairing
import Langlands.Global.AdelicWeakConstantTermChamberExtrapolation
import Langlands.Global.AdelicEisensteinUniformTemperednessStatement
import Langlands.Global.AdelicWavePacketRationalInvariance
import Mathlib.Topology.Semicontinuity.Basic

/-! # Weighted norm-one majorants for uniformly tempered families -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set
open scoped CategoryTheory.MonObj Topology NNReal ENNReal Pointwise

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "GA" => AdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "σ" => adelicLogHeight F G rho
local notation "τ" => fun q : Q => rationalLogHeight F G rho (normOneQuotientInclusion F G q)
local notation "rep" => fun q : Q => (Quotient.out q : normOneSubgroup F G).val

variable {Index : Type} (f : Index → AdelicGroupPoints F G → ℂ)

/-- A fixed exponent of the logarithmic height in the tempered bound on each
Siegel chamber, uniform over the family. -/
def HasUniformSiegelTemperedBound : Prop :=
  ∃ m : ℕ, ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T₀ ⟶ T), IsSiegelAlgebraicSetup F G T i ν T₀ j →
    ∀ (t : ℝ≥0ˣ) (Ω : Set GA), IsCompact Ω →
    ∃ B : ℝ, ∀ (s : Index) (a : intrinsicSubgroup F T₀),
      a ∈ weakSimpleRootChamber F T₀ T j G i ν t → ∀ w ∈ Ω,
        ‖f s (positiveMap F G T i T₀ j a * w)‖ ≤
          B * Real.sqrt (siegelModulus F G T i ν T₀ j a) *
            σ (positiveMap F G T i T₀ j a * w) ^ m

/-- A uniformly tempered family admits a common square-integrable majorant on the
norm-one quotient after division by a power of the quotient logarithmic height.
The majorant works for all right translations by one compact set. -/
def NormOneTemperedFamilyWeightStatement : Prop :=
  IsConnectedReductive G → IsClosedSubgroup rho → (∀ s, Continuous (f s)) →
  (∀ s, IsLeftInvariantUnder F G (rationalSubgroup F G) (f s)) →
  HasUniformSiegelTemperedBound rho f →
  ∀ (S : Set GA), IsCompact S →
    ∃ (n : ℕ) (b : Q → ℝ), MemLp b 2 dG ∧
      ∀ᵐ q : Q ∂dG, ∀ (s : Index), ∀ w ∈ S, ‖f s (rep q * w)‖ ≤ b q * τ q ^ n

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem normOneTemperedFamilyWeight : NormOneTemperedFamilyWeightStatement rho f := by
  classical
  intro hG hρ hC hInv hTemp S hS
  obtain ⟨m, hm⟩ := hTemp
  obtain ⟨T, i, ν, T₀, j, hSetup, C, t, Ω, hΩ, hDom⟩ :=
    normOneSiegelDominatedIntegrability F G hG rho hρ
  obtain ⟨Y, hY, hPoint⟩ := exists_isCompact_siegelPoint_eq_mul hG hSetup rho hρ C t hΩ
  obtain ⟨B, hB⟩ := hm T i ν T₀ j hSetup t (Y * S) (hY.mul hS)
  obtain ⟨L, hL, hAdd⟩ := exists_adelicLogHeight_mul_le_add rho
  obtain ⟨U, hU⟩ := (hS.image (continuous_adelicLogHeight rho)).bddAbove
  let C₀ := 1 + max U 0 + L
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hHeight {w : GA} (hw : w ∈ S) (x : GA) : σ (x * w) ≤ C₀ * σ x := by
    have hwu : σ w ≤ U := hU ⟨w, hw, rfl⟩
    have hx := one_le_adelicLogHeight rho x
    have hmul := mul_le_mul_of_nonneg_left hx (show 0 ≤ max U 0 + L by positivity)
    have h₁ : σ (x * w) ≤ σ x + max U 0 + L :=
      (hAdd x w).trans (by gcongr; exact hwu.trans (le_max_left _ _))
    dsimp only [C₀]
    linarith
  let A := (max B 0 + 1) * C₀ ^ m
  have hA : 0 < A := by dsimp only [A]; positivity
  let H (x : GA) : ℝ≥0∞ := ⨆ (s : Index) (w : S), ENNReal.ofReal (‖f s (x * w.val)‖ ^ 2 / A ^ 2)
  have hHm : Measurable H := by
    apply LowerSemicontinuous.measurable
    refine lowerSemicontinuous_iSup fun s => lowerSemicontinuous_iSup fun w => ?_
    exact (ENNReal.continuous_ofReal.comp
      (((hC s).comp (continuous_id.mul_const w.val)).norm.pow 2 |>.div_const _)).lowerSemicontinuous
  have hHi (r : GA) (hr : r ∈ rationalSubgroup F G) (x : GA) : H (r * x) = H x := by
    simp only [H, mul_assoc, hInv _ r hr]
  have hHpt : ∀ (a : intrinsicSubgroup F T₀) (x : GA),
      IsSiegelPoint F G T i ν T₀ j C t Ω a x → x ∈ normOneSubgroup F G →
        H x ≤ ENNReal.ofReal (siegelModulus F G T i ν T₀ j a * σ x ^ (2 * m)) := by
    intro a x hx hx₁
    have ha : a ∈ weakSimpleRootChamber F T₀ T j G i ν t := by
      obtain ⟨_, _, _, _, _, _, ha, _, _, _, _, _⟩ := hx
      exact ha
    obtain ⟨y, hy, he⟩ := hPoint a x hx hx₁
    refine iSup_le fun s => iSup_le fun w => ENNReal.ofReal_le_ofReal ?_
    let δ := siegelModulus F G T i ν T₀ j a
    have hδ : 0 ≤ δ := (siegelModulus_pos i ν j a).le
    have hF : ‖f s (x * w.val)‖ ≤ B * Real.sqrt δ * σ (x * w.val) ^ m := by
      have h := hB s a ha (y * w.val) (Set.mul_mem_mul hy w.property)
      rwa [← mul_assoc, ← he] at h
    have hσ : 0 ≤ σ (x * w.val) := zero_le_one.trans (one_le_adelicLogHeight rho _)
    have hB' : B ≤ max B 0 + 1 :=
      (le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)
    have hN : ‖f s (x * w.val)‖ ≤ A * Real.sqrt δ * σ x ^ m := by
      calc ‖f s (x * w.val)‖ ≤ B * Real.sqrt δ * σ (x * w.val) ^ m := hF
        _ ≤ (max B 0 + 1) * Real.sqrt δ * σ (x * w.val) ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (Real.sqrt_nonneg _))
            (pow_nonneg hσ _)
        _ ≤ (max B 0 + 1) * Real.sqrt δ * (C₀ * σ x) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ (hHeight w.property x) _) (by positivity)
        _ = _ := by rw [mul_pow]; dsimp only [A]; ring
    calc ‖f s (x * w.val)‖ ^ 2 / A ^ 2 ≤ (A * Real.sqrt δ * σ x ^ m) ^ 2 / A ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hN 2) (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ, mul_comm 2 m, pow_mul, mul_assoc]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hA.ne')
  obtain ⟨n, D, hFin⟩ := hDom (2 * m)
  let M (q : Q) : ℝ≥0∞ := H (rep q) * ENNReal.ofReal ((τ q ^ n)⁻¹)
  have hMfin : ∫⁻ q, M q ∂dG < ∞ :=
    (hFin H hHm hHi hHpt).trans_lt ENNReal.coe_lt_top
  have hMq : Measurable (fun q : Q => H (rep q)) := by
    refine LeftCosetSpace.measurable_comp_out (rationalNormOneSubgroup F G)
      (f := fun x : normOneSubgroup F G => H x.val) (hHm.comp measurable_subtype_coe) ?_
    intro r hr x
    obtain ⟨r₀, hr₀⟩ := hr
    have he := congrArg Subtype.val hr₀
    exact hHi _ ⟨r₀, he⟩ _
  have hτ : Measurable τ := (measurable_rationalLogHeight rho).comp
    (continuous_normOneQuotientInclusion F G).measurable
  have hMm : Measurable M := hMq.mul (ENNReal.measurable_ofReal.comp (hτ.pow_const _).inv)
  let b (q : Q) := A * Real.sqrt (M q).toReal
  have hb (q : Q) : 0 ≤ b q := mul_nonneg hA.le (Real.sqrt_nonneg _)
  have hbSq (q : Q) : b q ^ 2 = A ^ 2 * (M q).toReal := by
    simp only [b, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hbLp : MemLp b 2 dG := by
    apply (memLp_two_iff_integrable_sq_norm
      ((Real.continuous_sqrt.measurable.comp hMm.ennreal_toReal).const_mul A).aestronglyMeasurable).mpr
    refine (integrable_toReal_of_lintegral_ne_top hMm.aemeasurable hMfin.ne).const_mul (A ^ 2) |>.congr ?_
    exact Eventually.of_forall fun q => by
      change A ^ 2 * (M q).toReal = ‖b q‖ ^ 2
      rw [Real.norm_of_nonneg (hb q), hbSq]
  refine ⟨n, b, hbLp, ?_⟩
  filter_upwards [ae_lt_top' hMm.aemeasurable hMfin.ne] with q hq
  intro s w hw
  let l := τ q ^ n
  have hl : 1 ≤ l := one_le_pow₀ (one_le_rationalLogHeight rho _)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hd : ENNReal.ofReal (‖f s (rep q * w)‖ ^ 2 / A ^ 2) ≤ H (rep q) :=
    le_iSup_of_le s (le_iSup_of_le ⟨w, hw⟩ le_rfl)
  have hle : ENNReal.ofReal (‖f s (rep q * w)‖ ^ 2 / A ^ 2) * ENNReal.ofReal l⁻¹ ≤ M q := by
    change _ ≤ H (rep q) * ENNReal.ofReal l⁻¹
    gcongr
  have hreal := ENNReal.toReal_mono hq.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  change ‖f s (rep q * w)‖ ^ 2 / A ^ 2 * l⁻¹ ≤ (M q).toReal at hreal
  change ‖f s (rep q * w)‖ ≤ b q * l
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hb q) hl₀.le)).mp
  rw [mul_pow, hbSq]
  have hs : l ≤ l ^ 2 := by nlinarith
  calc ‖f s (rep q * w)‖ ^ 2 = (‖f s (rep q * w)‖ ^ 2 / A ^ 2 * l⁻¹) * (A ^ 2 * l) := by
        field_simp [hA.ne', hl₀.ne']
    _ ≤ (M q).toReal * (A ^ 2 * l) := mul_le_mul_of_nonneg_right hreal (by positivity)
    _ ≤ A ^ 2 * (M q).toReal * l ^ 2 := by
        rw [← mul_assoc, mul_comm (M q).toReal (A ^ 2)]
        exact mul_le_mul_of_nonneg_left hs (by positivity)

variable [TopologicalSpace Index] [FirstCountableTopology Index]

/-- Tests with every logarithmic moment in `L²` give absolutely convergent, continuous
norm-one pairings with a uniformly tempered family, locally in the parameter.
One integrable majorant works for all right translates in the given compact set. -/
theorem normOneTemperedPairingBounds (hG : IsConnectedReductive G) (hρ : IsClosedSubgroup rho)
    (C : Set Index) (hc : ∀ s ∈ C, Continuous (f s))
    (hInv : ∀ s ∈ C, IsLeftInvariantUnder F G (rationalSubgroup F G) (f s))
    (hParam : ∀ g, ContinuousOn (fun s => f s g) C)
    (hTemp : HasUniformSiegelTemperedBound rho (fun s : C => f s.val))
    (v : Q → ℂ) (hv : ∀ n : ℕ, MemLp (fun q => v q * ((τ q : ℝ) : ℂ) ^ n) 2 dG)
    (S : Set GA) (hS : IsCompact S) :
    let pairing (s : Index) (w : GA) (q : Q) := f s (rep q * w) * starRingEnd ℂ (v q)
    ∃ b : Q → ℝ, Integrable b dG ∧
      (∀ᵐ q ∂dG, ∀ s ∈ C, ∀ w ∈ S, ‖pairing s w q‖ ≤ b q) ∧
      (∀ s ∈ C, ∀ w ∈ S, Integrable (pairing s w) dG) ∧
      ∀ w ∈ S, ContinuousOn (fun s => ∫ q, pairing s w q ∂dG) C := by
  intro pairing
  obtain ⟨n, b, hb, hBd⟩ := normOneTemperedFamilyWeight rho (fun s : C => f s.val)
    hG hρ (fun s => hc s.val s.property) (fun s => hInv s.val s.property) hTemp S hS
  let bound (q : Q) := b q * ‖v q * ((τ q : ℝ) : ℂ) ^ n‖
  have hB : Integrable bound dG := hb.integrable_mul (hv n).norm
  have hBounds : ∀ᵐ q ∂dG, ∀ s ∈ C, ∀ w ∈ S, ‖pairing s w q‖ ≤ bound q := by
    filter_upwards [hBd] with q hq s hs w hw
    have hτ : 0 ≤ τ q := zero_le_one.trans (one_le_rationalLogHeight rho _)
    calc ‖pairing s w q‖ = ‖f s (rep q * w)‖ * ‖v q‖ := by simp [pairing]
      _ ≤ (b q * τ q ^ n) * ‖v q‖ :=
        mul_le_mul_of_nonneg_right (hq ⟨s, hs⟩ w hw) (norm_nonneg _)
      _ = bound q := by
        simp only [bound, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ]
        ring
  have hvMeas : AEStronglyMeasurable v dG := by
    simpa only [pow_zero, mul_one] using (hv 0).aestronglyMeasurable
  have hMeas (s : Index) (hs : s ∈ C) (w : GA) : AEStronglyMeasurable (pairing s w) dG := by
    have hfs : Continuous (normOneRationalRestriction (fun x => f s (x * w))) :=
      continuous_normOneRationalRestriction ((hc s hs).comp (continuous_id.mul_const w))
        (fun r hr x => by simpa only [mul_assoc] using hInv s hs r hr (x * w))
    exact hfs.aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable hvMeas)
  refine ⟨bound, hB, hBounds, fun s hs w hw => ?_, fun w hw => ?_⟩
  · exact hB.mono' (hMeas s hs w) (hBounds.mono fun q hq => hq s hs w hw)
  · exact continuousOn_of_dominated (fun s hs => hMeas s hs w)
      (fun s hs => hBounds.mono fun q hq => hq s hs w hw) hB
      (Eventually.of_forall fun q => (hParam (rep q * w)).mul continuousOn_const)

section Eisenstein

variable {P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P}
  {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) [Mono r.data.i.hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

/-- Absolute convergence and parameter continuity for the continued Eisenstein pairing
of Delorme (4.6), using uniform temperedness and the weighted `L²` bounds on the test. -/
def NormOneEisensteinPairingBoundsStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  EisensteinUniformTemperednessStatement → EisensteinImaginaryJointContinuityStatement →
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ φ : GA → ℂ, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
    ∀ (E : ComplexCharacterParameter F P → GA → ℂ) (D : Set (ComplexCharacterParameter F P)),
    range (imaginaryParameter F P) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
      (C : Set (Fin n → ℝ)), IsCompact C → ∀ S : Set GA, IsCompact S →
    ∀ ψ : GA → ℂ,
    (∀ m : ℕ, MemLp (fun q => normOneRationalRestriction ψ q * ((τ q : ℝ) : ℂ) ^ m) 2 dG) →
    let pairing (x : Fin n → ℝ) (w : GA) :=
      normOneCuspidalPairingIntegrand (E (imaginaryParameter F P (e x))) ψ w
    ∃ b : Q → ℝ, Integrable b dG ∧
      (∀ᵐ q ∂dG, ∀ x ∈ C, ∀ w ∈ S, ‖pairing x w q‖ ≤ b q) ∧
      (∀ x ∈ C, ∀ w ∈ S, Integrable (pairing x w) dG) ∧
      ∀ w ∈ S, ContinuousOn (fun x => ∫ q, pairing x w q ∂dG) C

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem normOneEisensteinPairingBounds :
    NormOneEisensteinPairingBoundsStatement (iU := iU) rho r hA hT hK := by
  intro hTemp hJoint hG hU d hsmooth hcalc hMax hρ φ hφ E D hAxis hE hReg n e C hC S hS ψ hψ pairing
  let E₀ (x : Fin n → ℝ) := E (imaginaryParameter F P (e x))
  have hc := hJoint F G P M U A p iU l a r hA hT hG hU K hK rho hsmooth hcalc φ hMax hρ hφ
    E D hAxis hE hReg n e
  have hi (x : Fin n → ℝ) : IsLeftInvariantUnder F G (rationalSubgroup F G) (E₀ x) :=
    eisensteinContinuation_leftRationalInvariant hK hφ.1.1 hU r hA hT hG hE hReg
      (hAxis (mem_range_self (e x)))
  have hTempered : HasUniformSiegelTemperedBound rho (fun x : C => E₀ x.val) := by
    obtain ⟨m, hm⟩ := hTemp F G P M U A p iU l a r hA hT hG hU K hK rho hsmooth hcalc φ hMax hρ hφ
      E D hAxis hE hReg n e C hC
    refine ⟨m, fun T i ν T₀ j hSetup t Ω hΩ => ?_⟩
    obtain ⟨B, hB⟩ := hm T i ν T₀ j hSetup t Ω hΩ
    exact ⟨B, fun x y hy w hw => by
      simpa only [E₀, one_mul] using
        hB x.val x.property 1 (Subgroup.one_mem _) y hy w hw⟩
  exact normOneTemperedPairingBounds rho E₀ hG hρ C
    (fun x _ => hc.comp (continuous_const.prodMk continuous_id)) (fun x _ => hi x)
    (fun g => (hc.comp (continuous_id.prodMk continuous_const)).continuousOn) hTempered
    (normOneRationalRestriction ψ) hψ S hS

end Eisenstein

end Langlands.Global
