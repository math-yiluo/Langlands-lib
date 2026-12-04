import Langlands.Global.AdelicCharacteristicShellSiegelCone
import Langlands.Global.AdelicEisensteinActualWeakTermConeDecay
import Langlands.Global.AdelicWeightedTestWeakTermConeDecay
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicWeakConstantTermAssembly
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Global.AdelicWeakOrthogonalityRankZero
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof

/-! # Pointwise weak constant-term bounds on comparable characteristic shells -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  ArthurTruncation Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p closedU

private local instance shellLeviAffine (Q : StandardIndex F G fam.i fam.ν) : IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance shellLeviFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)

/-- The four pointwise comparisons on a proper characteristic shell. The continued
Eisenstein series and a logarithmically square-integrable test are bounded by a
polynomial in the cutoff norm times the actual minimal half-modulus. Their errors
from the weak constant terms along the shell index are exponentially small times
the same half-modulus. The threshold is independent of the sector margin and the
bounded set of imaginary parameters. The bounds include the minimal shell. -/
def EisensteinCharacteristicShellBoundsStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → EisensteinImaginaryContinuationStatement →
  Set.Nonempty Δ → C.compactSubgroup = K → IsRationalCovering C →
  IsMaximalCompactSubgroup F G K →
  (∀ J, IsMaximalCompactSubgroup F (fam.M J)
    (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) → IsClosedSubgroup rho →
  ∀ (P : Idx), P ≠ fam.top → ∀ Φ φ : A → ℂ,
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (hKP : IsIwasawaCompact (fam.p P) K)
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : Param[P] → A → ℂ) (DE : Set Param[P]),
    range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P))
    (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)),
    ∃ Rg : ℝ, ∀ δ > (0 : ℝ), ∀ B₀ : Set (Fin n → ℝ), Bornology.IsBounded B₀ →
    ∀ Q : Idx, Q ≠ fam.top →
      ∃ (M ε : ℝ) (p : ℕ), 0 < M ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ χ χΦ : A → ℂ,
        fam.IsWeakConstantTerm hsmooth Kinf rho Q (E (imaginaryParameter F (fam.P P) (e x))) χ →
        fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ χΦ →
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter Rg (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      ∀ g ∈ fam.characteristicShellPoints Q hK C T₀ (eT.symm t) (eT.symm s),
        ‖E (imaginaryParameter F (fam.P P) (e x)) g.val‖ ≤
            ‖fam.minimalShellHalfModulus hK g.val‖ * (M * (1 + ‖t‖) ^ p) ∧
          ‖Φ g.val‖ ≤ ‖fam.minimalShellHalfModulus hK g.val‖ * (M * (1 + ‖t‖) ^ p) ∧
          ‖E (imaginaryParameter F (fam.P P) (e x)) g.val - χ g.val‖ ≤
            ‖fam.minimalShellHalfModulus hK g.val‖ * (M * Real.exp (-(ε * ‖t‖))) ∧
          ‖Φ g.val - χΦ g.val‖ ≤
            ‖fam.minimalShellHalfModulus hK g.val‖ * (M * Real.exp (-(ε * ‖t‖)))

set_option maxHeartbeats 6300000 in
set_option synthInstance.maxHeartbeats 700000 in
theorem eisensteinCharacteristicShellBounds :
    fam.EisensteinCharacteristicShellBoundsStatement hK C T₀ rho hsmooth hcalc := by
  classical
  intro hWB hCont hΔ hC hCov hMax hMaxM hrho P hP Φ φ hΦ hφ hKP r _ _ _ hA hT E DE hDE hE hReg n m e eT
  let hG := fam.connectedReductive
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst N
      exact absurd (fam.standardIndex_eq_top_of_rank_zero rho hrho P) hP
    · exact h0
  let r₀ := fam.rootPresentation P
  let hA₀ := fam.isSplitTorus_splitComponent P
  let hT₀ := fam.isSplitTorus_torus
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  let : Finite (relativeWeylGroup fam.i) := hG.finite_relativeWeylGroup _ fam.maximalSplit
  let : Fintype (relativeWeylGroup fam.i) := Fintype.ofFinite _
  let : Mono (CommGroupScheme.groupHom (fam.f P)).hom.hom.left := r₀.mono_groupHom_f
  have hReg₀ : ∃ T : ℝ, ∀ lam, r₀.IsRegularParameter hA₀ hT₀ T lam → E lam = hKP.eisensteinSeries φ lam := by
    obtain ⟨R, hR⟩ := hReg
    obtain ⟨T, hT'⟩ := rootPresentationRegularityComparison F G (fam.P P) (fam.M P)
      (fam.P P) (fam.M P) (fam.A P) (fam.A P) (fam.p P) (fam.l P) (fam.a P) r
      (fam.p P) (fam.l P) (fam.a P) r₀ hA hT hA₀ hT₀ hG (𝟙 _) (Category.id_comp _) rfl rfl R
    refine ⟨T, fun lam hlam => hR _ (hT' lam ?_)⟩
    rwa [parameterRestrict_id, LinearMap.id_apply]
  have hDec : AdelicAutomorphicExponentDecompositionStatement :=
    adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness
  have hCTAut : AdelicStandardConstantTermAutomorphyStatement := by
    intro F _ _ G _ _ _ _ K _ _ rho hsmooth _ hrho fam _ Q₁ Q₂ hQP f hf
    exact constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho
      Q₂ Q₁ hQP f hf
  obtain ⟨Ts, j, hSetup, τ, Ω, hΩ, Rg, B, L, hB, hL, hGeom⟩ :=
    fam.characteristicShellSiegelCone hK C rho eT hΔ hC hCov hrho T₀
  let C₁ : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅) :=
    ⟨{1}, {1}, isCompact_singleton, isCompact_singleton, ⊥,
      by simpa only [Subgroup.coe_bot] using (isCompact_singleton (x := (1 : A)))⟩
  obtain ⟨pΦ, hΦp⟩ := logSquareIntegrableSiegelDerivativeBounds F G hG K rho hsmooth hcalc
    hMax hrho fam hK Φ hΦ fam.T fam.i fam.ν Ts j hSetup C₁ τ Ω hΩ
  obtain ⟨BΦ, hBΦ, hΦp⟩ := hΦp []
  refine ⟨Rg, ?_⟩
  intro δ hδ B₀ hB₀ Q hQ
  have hΔQ : (Δ \ Q.val).Nonempty := by
    by_contra h
    exact hQ (Subtype.ext (Subset.antisymm Q.property
      (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h))))
  have hAperture : 0 < δ / (2 * B) := by positivity
  obtain ⟨pE, hTemper⟩ := eisensteinUniformTemperedness F G (fam.P P) (fam.M P) (fam.U P) (fam.A P)
    (fam.p P) (fam.iU P) (fam.l P) (fam.a P) r hA hT hG (fam.isUnipotentRadical P)
    K hKP rho hsmooth hcalc φ hMax hrho hφ E DE hDE hE hReg n e (closure B₀) hB₀.isCompact_closure
  obtain ⟨BE, hTemper⟩ := hTemper fam.T fam.i fam.ν Ts j hSetup τ Ω hΩ
  obtain ⟨BerrE, εE, hBerrE, hεE, hErrE⟩ := fam.eisensteinActualWeakTermConeDecay (I := P) (J := Q) hKP rho hsmooth
    (fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)) (fam.isIwasawaCompact_index hK Q)
    hWB hCont hDec hMax hMaxM hrho φ hφ E DE hDE hE hReg₀ e (closure B₀)
    hB₀.isCompact_closure Ts j hSetup hΔQ (δ / (2 * B)) hAperture τ Ω hΩ
  obtain ⟨wΦ, hwΦ⟩ := logSquareIntegrableWeakConstantTermExistence_of_automorphy hCTAut hDec
    F G hG K rho hsmooth hcalc hMax hrho fam hK Φ hΦ Q
  obtain ⟨BerrΦ, εΦ, hBerrΦ, hεΦ, hErrΦ⟩ := fam.weightedTestWeakTermConeDecay rho hsmooth hcalc j
    hK hMax hrho hN hSetup Φ hΦ Q wΦ hwΦ (δ / (2 * B)) hAperture τ Ω hΩ
  let M := 1 + max BE 0 * L ^ pE + BΦ * L ^ pΦ + BerrE + BerrΦ
  let ε := min εE εΦ * B
  let p := max pE pΦ
  have hME : 0 ≤ max BE 0 * L ^ pE := mul_nonneg (le_max_right _ _) (pow_nonneg hL.le _)
  have hMΦ : 0 ≤ BΦ * L ^ pΦ := mul_nonneg hBΦ (pow_nonneg hL.le _)
  have hM : 0 < M := by dsimp only [M]; linarith
  have hMerrE : BerrE ≤ M := by dsimp only [M]; linarith
  have hMerrΦ : BerrΦ ≤ M := by dsimp only [M]; linarith
  refine ⟨M, ε, p, hM, mul_pos (lt_min hεE hεΦ) hB, ?_⟩
  intro x hx χ χΦ hχ hχΦ t ht s hs hReg' hst g hg
  obtain ⟨q, hq, a, ha, w, hw, hEq, hMod, hHeight, hRoot, hCone⟩ :=
    hGeom δ hδ t ht s hs hReg' hst Q g hg
  let v := Real.sqrt (siegelModulus F G fam.T fam.i fam.ν Ts j a)
  let T := 1 + ‖t‖
  have hT₁ : 1 ≤ T := le_add_of_nonneg_right (norm_nonneg t)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hMod' : ‖fam.minimalShellHalfModulus hK g.val‖ = v := by
    rw [hMod, Complex.norm_real, Real.norm_of_nonneg hv]
  let lam := imaginaryParameter F (fam.P P) (e x)
  let R := B * T
  have hR : 0 ≤ R := mul_nonneg hB.le (zero_le_one.trans hT₁)
  have hP₀ : q ∈ rationalImage F (fam.p fam.bot) := by
    have he := (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2.trans
      (fam.isCompatible fam.bot).parabolic_eq.symm
    exact rationalImage_le_of_range_le _ _ he.le ((mem_parabolicRationalImage_iff _ _).mp hq)
  have hqG := rationalImage_le_rationalSubgroup (fam.p fam.bot) hP₀
  have hqQ := fam.rationalImage_le_parabolicQuotientSubgroup_of_le (show fam.bot ≤ Q from empty_subset _) hP₀
  have hEr : E lam (q * g.val) = E lam g.val :=
    eisensteinContinuation_leftRationalInvariant hKP hφ.1.1 (fam.isUnipotentRadical P) r hA hT hG
      hE hReg (hDE (mem_range_self (e x))) q hqG g.val
  have hΦr : Φ (q * g.val) = Φ g.val := hΦ.1.1 q hqG g.val
  have hχr : χ (q * g.val) = χ g.val := hχ.isAutomorphicOn.1 q hqQ g.val
  have hwΦr : wΦ (q * g.val) = χΦ g.val := by
    rw [hwΦ.isAutomorphicOn.1 q hqQ g.val, hwΦ.unique hχΦ]
  have hE1 := hTemper x (subset_closure hx) 1 (Subgroup.one_mem _) a ha w hw
  rw [one_mul, ← hEq, hEr] at hE1
  have hPoint : IsSiegelPoint F G fam.T fam.i fam.ν Ts j C₁ τ Ω a (q * g.val) :=
    ⟨1, one_mem _, 1, mem_singleton _, 1, mem_singleton _, ha, 1, one_mem _, w, hw, by simpa using hEq⟩
  have hΦ1 := hΦp a (q * g.val) hPoint
  rw [adelicIteratedDirectionalValue_nil, hΦr] at hΦ1
  have hσ : 0 ≤ adelicLogHeight F G rho (q * g.val) :=
    zero_le_one.trans (one_le_adelicLogHeight rho _)
  have hH (p : ℕ) : adelicLogHeight F G rho (q * g.val) ^ p ≤ (L * T) ^ p :=
    pow_le_pow_left₀ hσ hHeight p
  have hPoly (b : ℝ) (hb : 0 ≤ b) (p' : ℕ) (hp' : p' ≤ p) (hMb : b * L ^ p' ≤ M) :
      b * v * adelicLogHeight F G rho (q * g.val) ^ p' ≤ v * (M * T ^ p) := by
    calc
      _ ≤ b * v * (L * T) ^ p' := mul_le_mul_of_nonneg_left (hH p') (mul_nonneg hb hv)
      _ = v * ((b * L ^ p') * T ^ p') := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hMb (pow_le_pow_right₀ hT₁ hp') (pow_nonneg (zero_le_one.trans hT₁) _) hM.le) hv
  have hExp (eta : ℝ) (hη : 0 < eta) (hη' : min εE εΦ ≤ eta) :
      Real.exp (-(eta * R)) ≤ Real.exp (-(ε * ‖t‖)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    calc
      ε * ‖t‖ = min εE εΦ * (B * ‖t‖) := by dsimp only [ε]; ring
      _ ≤ eta * (B * ‖t‖) := mul_le_mul_of_nonneg_right hη' (mul_nonneg hB.le (norm_nonneg _))
      _ ≤ eta * R := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by dsimp only [T]; linarith) hB.le) hη.le
  have hErrE' := hErrE x (subset_closure hx) χ hχ a ha w hw R hR hRoot hCone
  change ‖E lam (positiveMap F G fam.T fam.i Ts j a * w) - χ (positiveMap F G fam.T fam.i Ts j a * w)‖ ≤ _ at hErrE'
  rw [← hEq, hEr, hχr] at hErrE'
  have hErrΦ' := hErrΦ a ha w hw R hR hRoot hCone
  rw [← hEq, hΦr, hwΦr] at hErrΦ'
  rw [hMod']
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (hE1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hv) (pow_nonneg hσ _))).trans
    apply hPoly _ (le_max_right _ _) _ (le_max_left _ _)
    dsimp only [M]
    linarith
  · exact hΦ1.trans (hPoly _ hBΦ _ (le_max_right _ _) (by
      dsimp only [M]; linarith))
  · refine hErrE'.trans ?_
    rw [show BerrE * v * Real.exp (-(εE * R)) = v * (BerrE * Real.exp (-(εE * R))) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hMerrE (hExp εE hεE (min_le_left _ _)) (Real.exp_pos _).le hM.le) hv
  · refine hErrΦ'.trans ?_
    rw [show BerrΦ * v * Real.exp (-(εΦ * R)) = v * (BerrΦ * Real.exp (-(εΦ * R))) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hMerrΦ (hExp εΦ hεΦ (min_le_right _ _)) (Real.exp_pos _).le hM.le) hv

end Langlands.Global.StandardParabolicFamily
