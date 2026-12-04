import Langlands.Global.AdelicWeightedTestConstantTermConeDecay
import Langlands.Global.AdelicSiegelExponentRayDetection
import Langlands.Global.AdelicWeakCentralSupport
import Langlands.Global.AdelicSiegelExponentSubunitarity
import Langlands.Global.AdelicSiegelRayDecay

/-! # Weak constant-term approximation of a logarithmically weighted test -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions AdelicSiegelFactors
  PositiveRealTorus ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {Ts : CommGroupScheme (Spec (CommRingCat.of F))} (j : Ts ⟶ fam.T)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Torus" => intrinsicSubgroup F Ts
local notation "chamber" => weakSimpleRootChamber F Ts fam.T j G fam.i fam.ν
local notation "aG" => positiveMap F G fam.T fam.i Ts j
local notation "half" => fun a : Torus => Real.sqrt (siegelModulus F G fam.T fam.i fam.ν Ts j a)
local notation "rootLog" => fun (a : Torus) (β : characterLattice fam.T) => logNormHom F Ts a.val (j ≫ β)
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

/-- In a Siegel cone whose omitted simple roots grow at least linearly with the
common logarithmic root bound, the difference between a logarithmically weighted
automorphic form and its weak constant term decays exponentially after division
by the square root of the Siegel modulus. -/
def WeightedTestWeakTermConeDecayStatement : Prop :=
  IsIwasawaCompact (fam.p fam.bot) K → IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  0 < N → IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν Ts j →
  ∀ Φ : A → ℂ, IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
  ∀ (J : Idx) (χ : A → ℂ), fam.IsWeakConstantTerm hsmooth Kinf rho J Φ χ →
  ∀ (aperture : ℝ), 0 < aperture → ∀ (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω →
    ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ a ∈ chamber t, ∀ w ∈ Ω, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ Δ, |rootLog a β| ≤ R) →
        (∀ α ∈ Δ \ J.val, aperture * R ≤ rootLog a α) →
        ‖Φ (aG a * w) - χ (aG a * w)‖ ≤ B * half a * Real.exp (-(ε * R))

set_option maxHeartbeats 4500000 in
theorem weightedTestWeakTermConeDecay :
    fam.WeightedTestWeakTermConeDecayStatement rho hsmooth hcalc j (K := K) := by
  classical
  intro hIwa hMax hrho hN hSetup Φ hΦ J χ hχ aperture hAp t Ω hΩ
  obtain ⟨B₀, ε₀, hB₀, hε₀, hFull⟩ :=
    fam.weightedTestConstantTermConeDecay rho hsmooth hcalc j hIwa hMax hrho hN
      hSetup Φ hΦ J aperture hAp t Ω hΩ
  obtain ⟨s, c, hd, hχ⟩ := hχ
  let P := fam.P J
  let R₀ := fam.relativeSimpleRoots J
  let root (α : R₀) : Δ := ⟨α.val,
    (mem_simpleFinset fam.connectedReductive fam.maximalSplit).mp (Finset.mem_filter.mp α.property).1⟩
  have hOmit (α : R₀) : α.val ∉ J.val := (Finset.mem_filter.mp α.property).2
  obtain ⟨r, hOff, hPos, hRays, hSplit⟩ := fam.exists_siegelFundamentalRays j hSetup
  choose a₀ ha₀ using fun α : R₀ => hSplit J (root α) (hOmit α)
  choose a₁ ha₁ hLift using fun α : R₀ => (a₀ α).property
  let b (α : R₀) : intrinsicSubgroup F (fam.A J) := ⟨a₁ α, ha₁ α⟩
  have hb (α : R₀) : map F (fam.A J).toGrp P (fam.a J ≫ fam.l J) (b α).val = (a₀ α).val :=
    hLift α
  have hLog (α : R₀) (β : characterLattice fam.T) :
      characterLog F (fam.A J).toGrp (b α).val (fam.f J ≫ β) = rootLog (r (root α)) β := by
    let v := map F Ts.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) (r (root α)).val
    have he : map F (fam.A J).toGrp G (fam.a J ≫ fam.l J ≫ fam.p J) (b α).val =
        map F fam.T.toGrp G fam.i v := by
      rw [← Category.assoc, map_comp_apply_of_hom, hb, ha₀]
      exact map_comp_apply_of_hom (CommGroupScheme.groupHom j) (r (root α)).val
    rw [fam.characterLog_splitComponent_restrict_of_same_image J _ v he, characterLog_map]
    rfl
  have hMain (α : R₀) : characterLog F (fam.A J).toGrp (b α).val (fam.f J ≫ α.val) ≠ 0 := by
    rw [hLog]
    exact (hPos (root α)).ne'
  have hZero (α β : R₀) (hne : β ≠ α) :
      characterLog F (fam.A J).toGrp (b α).val (fam.f J ≫ β.val) = 0 := by
    rw [hLog]
    exact hOff (root α) (root β) (fun h => hne (Subtype.ext (congrArg (fun r : Δ => r.val) h)))
  have hGrowth := fam.hasSiegelChamberGrowth_of_logSquareIntegrable j rho
    logSquareIntegrableSiegelDerivativeBounds hSetup hN hrho hMax hIwa hΦ
  have hCTGrowth := fam.hasSiegelChamberGrowth_constantTerm j rho hSetup hrho J hGrowth hΦ.1.1
  let S := s.filter (fun lam => parameterRealPart F P lam ≠ 0)
  have hEach (lam : S) : ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ a ∈ chamber t, ∀ w ∈ Ω, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ Δ, |rootLog a β| ≤ R) →
        (∀ α ∈ Δ \ J.val, aperture * R ≤ rootLog a α) →
        ‖c lam.val (aG a * w)‖ ≤ B * half a * Real.exp (-(ε * R)) := by
    by_cases hne : c lam.val = 0
    · refine ⟨0, 1, le_rfl, one_pos, fun a _ w _ R _ _ _ => ?_⟩
      simp only [hne, Pi.zero_apply, norm_zero, zero_mul, le_refl]
    obtain ⟨hmem, hNon⟩ := Finset.mem_filter.mp lam.property
    have hCentre := fam.weakCentralSupport J hsmooth Kinf rho (fam.isWeakConstantTerm_top hΦ)
      hd lam.val hmem hne
    have hSub (α : R₀) : ‖parameterPower F P lam.val
        (map F (fam.A J).toGrp P (fam.a J ≫ fam.l J) (b α).val)‖ ≤ 1 := by
      rw [hb]
      exact fam.norm_parameterPower_le_one_on_siegelRay j rho J standardNestedHalfModulusCompatibility
        hSetup hN hsmooth Kinf hd hCTGrowth (r (root α)) 1 (hRays (root α)) (a₀ α) (ha₀ α)
        lam.val hmem hne
    obtain ⟨α, hStrict⟩ := fam.siegelExponentRayDetection J b hMain hZero lam.val hCentre hSub hNon
    rw [hb] at hStrict
    have hComp : fam.HasSiegelChamberGrowth j rho (c lam.val) := by
      have hOrbit := fam.exponentComponent_mem_splitComponentOrbitSpan J hd.exponent lam.val hmem
      rw [← hd.sum_eq] at hOrbit
      exact fam.hasSiegelChamberGrowth_of_mem_splitComponentOrbitSpan j rho hN J hCTGrowth hOrbit
    have hSingleton : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J (c lam.val)
        {lam.val} c := by
      refine ⟨by simp, ?_, ?_⟩
      · intro mu hmu
        rw [Finset.mem_singleton.mp hmu]
        exact hd.automorphic lam.val hmem
      · intro mu hmu
        rw [Finset.mem_singleton.mp hmu]
        exact hd.exponent lam.val hmem
    obtain ⟨ε, hε, m, B, hB, hBound⟩ := fam.exists_siegelChamberRayDecay_of_exponentDecomposition
      j rho standardNestedHalfModulusCompatibility hSetup hN J hSingleton hComp (root α) (r (root α))
      (hRays (root α)) (hPos (root α))
      (fun β hβ hn => hOff (root α) ⟨β, hβ⟩ (fun he => hn (congrArg (fun r : Δ => r.val) he)))
      (a₀ α) (ha₀ α) (fun mu hmu _ => by rwa [Finset.mem_singleton.mp hmu]) t Ω hΩ
    let eta := ε * aperture / 2
    have hη : 0 < eta := half_pos (mul_pos hε hAp)
    obtain ⟨D, hD⟩ := ChamberDecay.exists_one_add_pow_mul_exp_neg_le hη m
    refine ⟨B * max D 0, eta, mul_nonneg hB (le_max_right _ _), hη, ?_⟩
    intro a ha w hw R hR hRoot hCone
    have hExp : Real.exp (-ε * rootLog a α.val) ≤ Real.exp (-(eta * R) + -(eta * R)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ -ε * (aperture * R) :=
          mul_le_mul_of_nonpos_left (hCone α.val ⟨(root α).property, hOmit α⟩) (neg_nonpos.mpr hε.le)
        _ = _ := by dsimp only [eta]; ring
    calc
      _ ≤ B * half a * (1 + R) ^ m * Real.exp (-ε * rootLog a α.val) :=
        hBound a ha w hw R hR (fun β hβ => (le_abs_self _).trans (hRoot β hβ))
      _ ≤ B * half a * (1 + R) ^ m * Real.exp (-(eta * R) + -(eta * R)) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = B * half a * ((1 + R) ^ m * Real.exp (-(eta * R))) * Real.exp (-(eta * R)) := by
        rw [Real.exp_add]
        ring
      _ ≤ B * half a * max D 0 * Real.exp (-(eta * R)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((hD R hR).trans (le_max_left _ _)) (by positivity))
          (Real.exp_pos _).le
      _ = _ := by ring
  choose B ε hB hε hBound using hEach
  obtain ⟨eta, hη, hηle⟩ : ∃ eta : ℝ, 0 < eta ∧ ∀ lam : S, eta ≤ ε lam := by
    rcases isEmpty_or_nonempty (S : Type) with hEmpty | hNonempty
    · exact ⟨1, one_pos, fun lam => (hEmpty.false lam).elim⟩
    · let : Nonempty S := hNonempty
      obtain ⟨lam, hmin⟩ := Finite.exists_min ε
      exact ⟨ε lam, hε lam, hmin⟩
  let C := ∑ lam : S, B lam
  have hC : 0 ≤ C := Finset.sum_nonneg fun lam _ => hB lam
  have hSum : fam.constantTerm J Φ = χ + ∑ lam ∈ S, c lam := by
    rw [hd.sum_eq, hχ, unitaryExponentSum]
    exact (Finset.sum_filter_add_sum_filter_not s (fun lam => parameterRealPart F P lam = 0) c).symm
  have hRem : fam.constantTerm J Φ - χ = ∑ lam : S, c lam.val := by
    rw [hSum, add_sub_cancel_left, ← Finset.sum_coe_sort S]
  let rate := min ε₀ eta
  refine ⟨B₀ + C, rate, add_nonneg hB₀ hC, lt_min hε₀ hη, ?_⟩
  intro a ha w hw R hR hRoot hCone
  let g := aG a * w
  have hExp (u : ℝ) (hu : rate ≤ u) : Real.exp (-(u * R)) ≤ Real.exp (-(rate * R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hu hR))
  have h₀ : ‖Φ g - fam.constantTerm J Φ g‖ ≤ B₀ * half a * Real.exp (-(rate * R)) :=
    (hFull a ha w hw R hR hRoot hCone).trans (mul_le_mul_of_nonneg_left
      (hExp ε₀ (min_le_left _ _)) (by positivity))
  have h₁ : ‖fam.constantTerm J Φ g - χ g‖ ≤ C * half a * Real.exp (-(rate * R)) := by
    change ‖(fam.constantTerm J Φ - χ) g‖ ≤ _
    rw [hRem, Finset.sum_apply]
    calc
      _ ≤ ∑ lam : S, ‖c lam.val g‖ := norm_sum_le _ _
      _ ≤ ∑ lam : S, B lam * half a * Real.exp (-(rate * R)) := by
        refine Finset.sum_le_sum fun lam _ => (hBound lam a ha w hw R hR hRoot hCone).trans ?_
        exact mul_le_mul_of_nonneg_left (hExp _ ((min_le_right _ _).trans (hηle lam)))
          (mul_nonneg (hB lam) (Real.sqrt_nonneg _))
      _ = _ := by simp only [C, Finset.sum_mul]
  calc
    _ = ‖(Φ g - fam.constantTerm J Φ g) + (fam.constantTerm J Φ g - χ g)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ B₀ * half a * Real.exp (-(rate * R)) + C * half a * Real.exp (-(rate * R)) := add_le_add h₀ h₁
    _ = _ := by ring

end Langlands.Global.StandardParabolicFamily
