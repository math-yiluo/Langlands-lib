import Langlands.Global.AdelicCharacteristicShellIncrementEstimate
import Langlands.Global.AdelicCharacteristicShellRootBounds
import Langlands.Global.AdelicCharacteristicShellSiegelRepresentative
import Langlands.Global.AdelicSiegelConstantTermGrowth
import Langlands.Global.AdelicSiegelRayDecay

/-! # Characteristic pairing increments from decay in one large simple root -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation
  PositiveRealTorus RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)
  {Ts : CommGroupScheme (Spec (CommRingCat.of F))} (j : Ts ⟶ fam.T)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "Id" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Torus" => intrinsicSubgroup F Ts
local notation "aG" => positiveMap F G fam.T fam.i Ts j
local notation "δM" => siegelModulus F G fam.T fam.i fam.ν Ts j
local notation "Ch" => weakSimpleRootChamber F Ts fam.T j G fam.i fam.ν
local notation "rootLog" => (fun (a : Torus) (α : characterLattice fam.T) =>
  characterLog F Ts.toGrp a.val (j ≫ α))

/-- The decay in a distinguished simple root needed for the full-source pairing estimate. -/
def HasSiegelSimpleRootDecay (φ : A → ℂ) : Prop :=
  ∀ α : Δ, ∀ (τ : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω →
    ∃ ε > (0 : ℝ), ∃ (m : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ a ∈ Ch τ, 0 ≤ rootLog a α.val → ∀ w ∈ Ω, ∀ L : ℝ, 0 ≤ L →
        (∀ β ∈ Δ, rootLog a β ≤ L) →
        ‖φ (aG a * w)‖ ≤ B * Real.sqrt (δM a) * (1 + L) ^ m * Real.exp (-ε * rootLog a α.val)

/-- A product of a rational-invariant form with simple-root decay and a rational-invariant
form of logarithmic chamber growth has exponentially small comparable characteristic
increments, assuming the full pairing is integrable. -/
def CharacteristicPairingRootDecayStatement : Prop :=
  C.compactSubgroup = K → IsRationalCovering C →
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν Ts j → IsClosedSubgroup rho → 0 < N →
  ∀ φ Φ : A → ℂ, Continuous φ → Continuous Φ →
    (∀ g ∈ rationalSubgroup F G, ∀ x, φ (g * x) = φ x) →
    (∀ g ∈ rationalSubgroup F G, ∀ x, Φ (g * x) = Φ x) →
    fam.HasSiegelSimpleRootDecay j φ → fam.HasSiegelChamberGrowth j rho Φ →
    Integrable (fam.truncatedPairingIntegrand 1 φ Φ) dg →
  ∀ {n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin n → ℝ)),
    ∃ R > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        dist (fam.truncatedPairing hK C T₀ (eT.symm t) 1 φ Φ)
          (fam.truncatedPairing hK C T₀ (eT.symm (t + s)) 1 φ Φ) ≤ B * Real.exp (-ε * ‖t‖)

set_option maxHeartbeats 6800000 in
theorem characteristicPairingRootDecay : fam.CharacteristicPairingRootDecayStatement hK C T₀ j rho := by
  classical
  intro hC hcov hsetup hrho hN φ Φ hContinuousφ hContinuousΦ hRatφ hRatΦ hDecay hGrowth hInt n eT
  let p (z : A₁) := φ z.val * star (Φ z.val)
  have hInv (q : Γ) (z : A₁) : p (q.val * z) = p z := by
    have hq : q.val.val ∈ rationalSubgroup F G := (rationalNormOneSubgroupInclusion F G q).property
    change φ (q.val.val * z.val) * star (Φ (q.val.val * z.val)) = p z
    rw [hRatφ _ hq, hRatΦ _ hq]
  let f := LeftCosetSpace.lift Γ p hInv
  have hF : f = fam.truncatedPairingIntegrand 1 φ Φ := by
    funext q
    let z : A₁ := q.out
    conv_lhs => rw [← show LeftCosetSpace.mk Γ z = q from Quotient.out_eq q]
    change p z = φ (z.val * fam.centralPoint 1) * star (Φ (z.val * fam.centralPoint 1))
    rw [show fam.centralPoint 1 = (1 : A) by simp [centralPoint], mul_one]
  have hMeas : Measurable f := ((LeftCosetSpace.continuous_iff Γ).mpr
    ((hContinuousφ.comp continuous_subtype_val).mul (continuous_star.comp
      (hContinuousΦ.comp continuous_subtype_val)))).measurable
  obtain ⟨τ, hRep⟩ := fam.characteristicShellSiegelRepresentative hK C j hsetup hC hcov T₀
  obtain ⟨Ω, hΩ, hFact⟩ := exists_isCompact_siegelPoint_eq_mul fam.connectedReductive hsetup rho hrho C τ
    (Ω := {1}) isCompact_singleton
  obtain ⟨D, hD, hRoot⟩ := fam.characteristicShellRootBounds eT T₀
  obtain ⟨V₀, hV₀, hHeight⟩ := fam.exists_logHeight_le_of_simpleRoot_bounds j rho hsetup hN τ
  obtain ⟨q, A₀, hA₀, hΦ⟩ := hGrowth τ Ω hΩ
  have hOn : ∀ δ > (0 : ℝ), ∀ Q : {Q : Id // Q ≠ fam.top}, ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter 1 (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      ∀ x ∈ fam.characteristicShellPoints Q.val hK C T₀ (eT.symm t) (eT.symm s),
        ‖f (LeftCosetSpace.mk Γ x)‖ ≤ ‖fam.minimalShellHalfModulus hK x.val‖ ^ 2 *
          (B * Real.exp (-ε * ‖t‖)) := by
    intro δ hδ Q
    obtain ⟨α, hα, hαQ⟩ : ∃ α ∈ Δ, α ∉ Q.val.val := by
      by_contra! hAll
      exact Q.property (Subtype.ext (le_antisymm Q.val.property hAll))
    obtain ⟨ε, hε, m, B₁, hB₁, hφ⟩ := hDecay ⟨α, hα⟩ τ Ω hΩ
    let d := (ε * δ) / 2
    have hd : 0 < d := half_pos (mul_pos hε hδ)
    obtain ⟨Z, hZ⟩ := ChamberDecay.exists_one_add_pow_mul_exp_neg_le hd (m + q)
    let B := B₁ * A₀ * V₀ ^ q * (1 + D) ^ (m + q)
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    refine ⟨B * max Z 0, d, mul_nonneg hB (le_max_right _ _), hd, fun t ht s hs hT hst x hx => ?_⟩
    obtain ⟨r, hr, a, X, hX, hRep', hOne, hMod, hLog⟩ := hRep Q.val (eT.symm t) (eT.symm s) x hx
    let y := r * x.val
    let L := D * (1 + ‖t‖)
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    obtain ⟨hUpper, hLower⟩ := hRoot δ t ht s hs hst Q.val X hX
    have ha : a ∈ Ch τ := by
      obtain ⟨_, _, _, _, _, _, ha, _⟩ := hRep'
      exact ha
    obtain ⟨w, hw, hy⟩ := hFact a y hRep' hOne
    have hLow : δ * ‖t‖ ≤ rootLog a α := by
      change δ * ‖t‖ ≤ characterLog F Ts.toGrp a.val (j ≫ α)
      rw [← hLog α hα]
      exact (hLower α ⟨hα, hαQ⟩).le
    have hUp (β : characterLattice fam.T) (hβ : β ∈ Δ) : rootLog a β ≤ L := by
      change characterLog F Ts.toGrp a.val (j ≫ β) ≤ L
      rw [← hLog β hβ]
      exact hUpper β hβ
    have hBound₁ : ‖φ y‖ ≤ B₁ * Real.sqrt (δM a) * (1 + L) ^ m * Real.exp (-ε * (δ * ‖t‖)) := by
      rw [hy]
      apply (hφ a ha ((mul_nonneg hδ.le (norm_nonneg _)).trans hLow) w hw L hL hUp).trans
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact mul_le_mul_of_nonpos_left hLow (neg_nonpos.mpr hε.le)
    have hBound₂ : ‖Φ y‖ ≤ A₀ * Real.sqrt (δM a) * (V₀ * (1 + L)) ^ q := by
      rw [hy]
      apply (hΦ a ha w hw).trans
      have hσ : 0 ≤ 1 + Real.log (adelicHeight F G rho (aG a)) :=
        add_nonneg zero_le_one (Real.log_nonneg (one_le_adelicHeight F G rho hN (aG a)))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ (hHeight a ha L hL hUp) _)
        (mul_nonneg hA₀ (Real.sqrt_nonneg _))
    have hrRat : r ∈ rationalSubgroup F G := rationalImage_le_rationalSubgroup _
      ((mem_parabolicRationalImage_iff _ _).mp hr)
    have hV : f (LeftCosetSpace.mk Γ x) = φ y * star (Φ y) := by
      change p x = _
      dsimp only [p, y]
      rw [hRatφ r hrRat, hRatΦ r hrRat]
    have hLUp : 1 + L ≤ (1 + D) * (1 + ‖t‖) := by dsimp only [L]; nlinarith [norm_nonneg t]
    have hExp : Real.exp (-ε * (δ * ‖t‖)) = Real.exp (-d * ‖t‖) * Real.exp (-d * ‖t‖) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [d]
      ring
    rw [hV, norm_mul, norm_star, hMod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (B₁ * Real.sqrt (δM a) * (1 + L) ^ m * Real.exp (-ε * (δ * ‖t‖))) *
          (A₀ * Real.sqrt (δM a) * (V₀ * (1 + L)) ^ q) :=
        mul_le_mul hBound₁ hBound₂ (norm_nonneg _) (by positivity)
      _ = Real.sqrt (δM a) ^ 2 * ((B₁ * A₀ * V₀ ^ q) * (1 + L) ^ (m + q) *
          Real.exp (-ε * (δ * ‖t‖))) := by rw [mul_pow, pow_add]; ring
      _ ≤ Real.sqrt (δM a) ^ 2 * ((B₁ * A₀ * V₀ ^ q) * ((1 + D) * (1 + ‖t‖)) ^ (m + q) *
          Real.exp (-ε * (δ * ‖t‖))) := by gcongr
      _ = Real.sqrt (δM a) ^ 2 * (B * ((1 + ‖t‖) ^ (m + q) * Real.exp (-d * ‖t‖)) *
          Real.exp (-d * ‖t‖)) := by rw [mul_pow, hExp]; dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa only [neg_mul] using (hZ ‖t‖ (norm_nonneg _)).trans (le_max_left Z 0)) hB)
          (Real.exp_nonneg _)) (sq_nonneg _)
  obtain ⟨R, hR, _, hEst⟩ := fam.characteristicShellIncrementEstimate hK C T₀ eT hC hcov
    f hMeas (hF.symm ▸ hInt) 1 hOn
  refine ⟨R, hR, ?_⟩
  unfold truncatedPairing
  simpa only [hF] using hEst

end Langlands.Global.StandardParabolicFamily
