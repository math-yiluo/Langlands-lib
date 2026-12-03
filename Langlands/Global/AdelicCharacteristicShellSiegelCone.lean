import Langlands.Global.AdelicCharacteristicShellSiegelRepresentative
import Langlands.Global.AdelicCharacteristicShellRootBounds
import Langlands.Global.AdelicSiegelPointTorusFactor
import Langlands.Global.AdelicConeShiftEquationDecay

/-! # Norm-one Siegel cone coordinates for comparable characteristic shells -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  {m : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ))

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "p₀" => Standard.parabolicHom fam.i fam.ν ∅

/-- Every comparable shell point admits a minimal-parabolic rational translate in a fixed
weak Siegel chamber with a compact right factor. For sufficiently regular cutoffs the
simple-root logarithms are bounded by `R = B (1 + ‖t‖)` and the omitted simple roots are
at least `δ R / (2 B)` in a sector of margin `δ`. The same translate has logarithmic
height bounded by `L (1 + ‖t‖)` and retains the actual shell half-modulus. -/
def CharacteristicShellSiegelConeStatement : Prop :=
  Set.Nonempty Δ → C.compactSubgroup = K → IsRationalCovering C → IsClosedSubgroup rho →
  ∀ T₀ : V fam.T,
    ∃ (Ts : CommGroupScheme (Spec (CommRingCat.of F))) (j : Ts ⟶ fam.T),
      IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν Ts j ∧
      ∃ (τ : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω ∧
      ∃ (R₀ B L : ℝ), 0 < B ∧ 0 < L ∧
      ∀ δ : ℝ, 0 < δ → ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      ∀ (Q : Idx) (g : H), g ∈ fam.characteristicShellPoints Q hK C T₀ (eT.symm t) (eT.symm s) →
        ∃ (q : A), q ∈ parabolicRationalImage p₀ ∧
        ∃ a : intrinsicSubgroup F Ts, a ∈ weakSimpleRootChamber F Ts fam.T j G fam.i fam.ν τ ∧
        ∃ w ∈ Ω,
          q * g.val = positiveMap F G fam.T fam.i Ts j a * w ∧
          fam.minimalShellHalfModulus hK g.val = (Real.sqrt (siegelModulus F G fam.T fam.i fam.ν Ts j a) : ℂ) ∧
          adelicLogHeight F G rho (q * g.val) ≤ L * (1 + ‖t‖) ∧
          (∀ β ∈ Δ, |logNormHom F Ts a.val (j ≫ β)| ≤ B * (1 + ‖t‖)) ∧
          (∀ α ∈ Δ \ Q.val, (δ / (2 * B)) * (B * (1 + ‖t‖)) ≤ logNormHom F Ts a.val (j ≫ α))

set_option maxHeartbeats 3700000 in
theorem characteristicShellSiegelCone : fam.CharacteristicShellSiegelConeStatement hK C rho eT := by
  classical
  intro hΔ hC hCov hrho T₀
  let hG := fam.connectedReductive
  obtain ⟨Ts, j, hSetup⟩ := exists_isSiegelAlgebraicSetup hG fam.i fam.maximalSplit fam.ν fam.generic
  obtain ⟨τ, hRep⟩ := fam.characteristicShellSiegelRepresentative hK C j hSetup hC hCov T₀
  obtain ⟨Ω, hΩ, hCompact⟩ := exists_isCompact_siegelPoint_eq_mul hG hSetup rho hrho C τ
    (isCompact_singleton (x := (1 : A)))
  obtain ⟨c, hc, hHeight⟩ := ConeShiftDecay.exists_adelicLogHeight_le hG hSetup rho hΩ
  obtain ⟨B₀, hB₀, hRoot⟩ := fam.characteristicShellRootBounds eT T₀
  let : Fintype Δ := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).fintype
  let D := ∑ β : Δ, |eval fam.T β.val T₀|
  have hD : 0 ≤ D := Finset.sum_nonneg fun β _ => abs_nonneg _
  let B := B₀ + D + 1
  have hB : 0 < B := by dsimp only [B]; linarith
  let L := (c + 1) * (1 + B)
  have hL : 0 < L := by dsimp only [L]; positivity
  obtain ⟨α₀, hα₀⟩ := hΔ
  let ℓ := ((eval fam.T α₀).comp eT.symm.toLinearMap).toContinuousLinearMap
  let R₀ := ‖ℓ‖ + 1
  refine ⟨Ts, j, hSetup, τ, Ω, hΩ, R₀, B, L, hB, hL, ?_⟩
  intro δ hδ t ht s hs hReg hsNorm Q g hg
  have htOne : 1 ≤ ‖t‖ := by
    have h := (hReg.2 α₀ hα₀).trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (ℓ.le_opNorm t)))
    change ‖ℓ‖ + 1 ≤ ‖ℓ‖ * ‖t‖ at h
    by_contra! ht'
    linarith [mul_le_mul_of_nonneg_left ht'.le (norm_nonneg ℓ)]
  obtain ⟨q, hq, a, X, hX, hSiegel, hgOne, hMod, hLog⟩ := hRep Q (eT.symm t) (eT.symm s) g hg
  obtain ⟨w, hw, hEq⟩ := hCompact a (q * g.val) hSiegel hgOne
  have ha : a ∈ weakSimpleRootChamber F Ts fam.T j G fam.i fam.ν τ := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := hSiegel
    exact h
  have hα (β : characterLattice fam.T) (hβ : β ∈ Δ) :
      logNormHom F Ts a.val (j ≫ β) = eval fam.T β X := (hLog β hβ).symm
  obtain ⟨hUpper, hOmitted⟩ := hRoot δ t ht s hs hsNorm Q X hX
  let R := B * (1 + ‖t‖)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hAbs (β : characterLattice fam.T) (hβ : β ∈ Δ) : |logNormHom F Ts a.val (j ≫ β)| ≤ R := by
    rw [hα β hβ]
    apply abs_le.mpr
    have hLower := hX.2.2.1 β hβ
    rw [map_sub] at hLower
    let b : Δ := ⟨β, hβ⟩
    have hD' : |eval fam.T β T₀| ≤ D :=
      Finset.single_le_sum (fun root _ => abs_nonneg (eval fam.T root.val T₀)) (Finset.mem_univ b)
    have hB₁ : B₀ ≤ B := by dsimp only [B]; linarith
    have hD₁ : D ≤ R := by
      calc
        _ ≤ B := by dsimp only [B]; linarith
        _ ≤ R := le_mul_of_one_le_right hB.le (le_add_of_nonneg_right (norm_nonneg t))
    exact ⟨by linarith [neg_abs_le (eval fam.T β T₀)],
      (hUpper β hβ).trans (mul_le_mul_of_nonneg_right hB₁ (by positivity))⟩
  have hCone (α : characterLattice fam.T) (hαQ : α ∈ Δ \ Q.val) :
      (δ / (2 * B)) * R ≤ logNormHom F Ts a.val (j ≫ α) := by
    rw [hα α hαQ.1]
    calc
      _ = (δ / 2) * (1 + ‖t‖) := by
        dsimp only [R]
        field_simp [hB.ne']
      _ ≤ δ * ‖t‖ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr htOne)]
      _ ≤ _ := (hOmitted α hαQ).le
  refine ⟨q, hq, a, ha, w, hw, hEq, hMod, ?_, hAbs, hCone⟩
  rw [hEq]
  calc
    _ ≤ c * (1 + R) := hHeight a R hR hAbs w hw
    _ ≤ (c + 1) * (1 + R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (c + 1) * ((1 + B) * (1 + ‖t‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [R]
      nlinarith [norm_nonneg t]
    _ = _ := by simp only [L, mul_assoc]

end Langlands.Global.StandardParabolicFamily
