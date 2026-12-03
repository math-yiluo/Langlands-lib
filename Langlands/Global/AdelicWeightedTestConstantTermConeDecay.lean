import Langlands.Global.AdelicWeakOrbitDecay
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeBoundsProof
import Langlands.Global.AdelicWavePacketChamberDecayReduction

/-! # Full constant-term approximation of a logarithmically weighted test -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions AdelicSiegelFactors
  PositiveRealTorus RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {Ts : CommGroupScheme (Spec (CommRingCat.of F))} (j : Ts ⟶ fam.T)

attribute [local instance] positiveSplitComponentCommGroup

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Torus" => intrinsicSubgroup F Ts
local notation "chamber" => weakSimpleRootChamber F Ts fam.T j G fam.i fam.ν
local notation "aG" => positiveMap F G fam.T fam.i Ts j
local notation "σ" => (fun a : Torus => 1 + Real.log (adelicHeight F G rho (aG a)))
local notation "half" => fun a : Torus => Real.sqrt (siegelModulus F G fam.T fam.i fam.ν Ts j a)

/-- In a Siegel cone whose omitted simple roots are bounded below by the aperture
times the common root bound, a weighted automorphic form differs from its full
constant term by the half-modulus times an exponentially decreasing bound. -/
def WeightedTestConstantTermConeDecayStatement : Prop :=
  IsIwasawaCompact (fam.p fam.bot) K → IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  0 < N → IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν Ts j →
  ∀ Φ : A → ℂ, IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
  ∀ (J : Idx) (aperture : ℝ), 0 < aperture →
  ∀ (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω →
    ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ a ∈ chamber t, ∀ w ∈ Ω, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ Δ, |logNormHom F Ts a.val (j ≫ β)| ≤ R) →
        (∀ α ∈ Δ \ J.val, aperture * R ≤ logNormHom F Ts a.val (j ≫ α)) →
        ‖Φ (aG a * w) - fam.constantTerm J Φ (aG a * w)‖ ≤ B * half a * Real.exp (-(ε * R))

set_option maxHeartbeats 5500000 in
theorem weightedTestConstantTermConeDecay :
    fam.WeightedTestConstantTermConeDecayStatement rho hsmooth hcalc j (K := K) := by
  classical
  intro hIwa hMax hrho hN hSetup Φ hΦ J aperture hAp t Ω hΩ
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  have hTop : fam.IsAutomorphicOn hsmooth Kinf rho fam.top Φ :=
    (fam.isWeakConstantTerm_top hΦ).isAutomorphicOn
  have hCTAut (P : Idx) : fam.IsAutomorphicOn hsmooth Kinf rho P (fam.constantTerm P Φ) :=
    constantTermAutomorphy F G fam Kinf rho hsmooth hrho fam.top P (fam.le_top P) Φ hTop
  let Φc : ContinuousRationalFunctions F G := ⟨⟨Φ, fun u x => hΦ.1.1 _ ⟨u, rfl⟩ x⟩, hΦ.1.2.1.1⟩
  let κ : ℝ := 1 / (Module.finrank ℚ F : ℝ)
  have hκ : 0 < κ := one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  obtain ⟨V, hV, hHeight⟩ := fam.exists_logHeight_le_of_simpleRoot_bounds j rho hSetup hN t
  have hStep (P : Idx) (α : P.val) :
      ∃ (B : ℝ) (p : ℕ), 0 ≤ B ∧
        ∀ a ∈ chamber t, ∀ w ∈ Ω, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ Δ, |logNormHom F Ts a.val (j ≫ β)| ≤ R) →
        ‖fam.constantTerm P Φ (aG a * w) -
          fam.constantTerm (fam.removeSimpleRoot P α.val) Φ (aG a * w)‖ ≤
          B * half a * (1 + R) ^ p * Real.exp (-κ * logNormHom F Ts a.val (j ≫ α.val)) := by
    let Q := fam.removeSimpleRoot P α.val
    have hQP : Q ≤ P := (fam.removeSimpleRoot_lt P α.property).le
    have hComp : fam.constantTerm Q (fam.constantTerm P Φ) = fam.constantTerm Q Φ := by
      have hI : fam.interIndex Q P = Q := Subtype.ext (Set.inter_eq_left.mpr hQP)
      exact (fam.constantTerm_constantTerm Q P Φc).trans (by rw [hI]; rfl)
    have hOrbit : fam.constantTerm P Φ ∈ fam.splitComponentOrbitSpan P (fam.constantTerm P Φ) :=
      Submodule.subset_span ⟨1, by simp⟩
    obtain ⟨m, C, hC, hDecay⟩ := fam.hasWeightedSiegelChamberGrowth_relativeRemainder
      j rho hsmooth P logSquareIntegrableSiegelDerivativeBounds hSetup hN hrho hMax hIwa hΦ
      (hCTAut P) hOrbit α (hCTAut (fam.omitSimpleRoot α.val)) t Ω hΩ
    refine ⟨C * V ^ m, m, mul_nonneg hC (pow_nonneg hV _), fun a ha w hw R hR hRoot => ?_⟩
    have hBound := hDecay a ha w hw
    change ‖fam.constantTerm P Φ (aG a * w) - fam.constantTerm Q (fam.constantTerm P Φ) (aG a * w)‖ ≤
      C * (half a * relativeCharacterDecay j α.val a) * (σ a) ^ m at hBound
    rw [hComp] at hBound
    have hp : 0 < ((normCharacter F Ts (j ≫ α.val) a : ℝ≥0) : ℝ) := by
      exact_mod_cast (normCharacter F Ts (j ≫ α.val) a).ne_zero.bot_lt
    have hExp : relativeCharacterDecay j α.val a =
        Real.exp (-κ * logNormHom F Ts a.val (j ≫ α.val)) := by
      rw [relativeCharacterDecay, Real.rpow_def_of_pos hp]
      change Real.exp (Real.log _ * _) = Real.exp (-κ * Real.log _)
      congr 1
      dsimp only [κ]
      ring
    have hσ : 0 ≤ σ a := by
      exact add_nonneg zero_le_one (Real.log_nonneg (one_le_adelicHeight F G rho hN (aG a)))
    have hH := hHeight a ha R hR (fun β hβ => (le_abs_self _).trans (hRoot β hβ))
    rw [hExp] at hBound
    calc
      _ ≤ C * (half a * Real.exp (-κ * logNormHom F Ts a.val (j ≫ α.val))) * (V * (1 + R)) ^ m :=
        hBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ hH _)
          (mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)))
      _ = _ := by rw [mul_pow]; ring
  let rate := κ * aperture
  have hRate : 0 < rate := mul_pos hκ hAp
  have hFiniteRoots := fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν
  have hChain (l : ℕ) (Q : Idx) (hJQ : J.val ⊆ Q.val) (hcard : (Δ \ Q.val).ncard = l) :
      ∃ (B : ℝ) (p : ℕ), 0 ≤ B ∧
        ∀ a ∈ chamber t, ∀ w ∈ Ω, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ Δ, |logNormHom F Ts a.val (j ≫ β)| ≤ R) →
        (∀ α ∈ Δ \ J.val, aperture * R ≤ logNormHom F Ts a.val (j ≫ α)) →
        ‖Φ (aG a * w) - fam.constantTerm Q Φ (aG a * w)‖ ≤
          B * half a * (1 + R) ^ p * Real.exp (-(rate * R)) := by
    induction l generalizing Q with
    | zero =>
      have hQ : Q = fam.top := by
        apply Subtype.ext
        have he := (Set.ncard_eq_zero (hFiniteRoots.subset fun x hx => hx.1)).mp hcard
        exact Subset.antisymm Q.property (Set.sdiff_eq_empty.mp he)
      subst Q
      refine ⟨0, 0, le_rfl, fun a ha w hw R hR hRoot hCone => ?_⟩
      simp only [constantTerm_top, sub_self, norm_zero, zero_mul, le_refl]
    | succ l ih =>
      obtain ⟨α, hα, hαQ⟩ := Set.nonempty_of_ncard_ne_zero (show (Δ \ Q.val).ncard ≠ 0 by omega)
      let P : Idx := ⟨insert α Q.val, insert_subset hα Q.property⟩
      have he : Δ \ P.val = (Δ \ Q.val) \ {α} := by
        ext y
        simp only [P, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        tauto
      have hcP : (Δ \ P.val).ncard = l := by
        rw [he, Set.ncard_sdiff_singleton_of_mem (show α ∈ Δ \ Q.val from ⟨hα, hαQ⟩), hcard]
        omega
      have hPQ : fam.removeSimpleRoot P α = Q := by
        apply Subtype.ext
        ext y
        change y ∈ insert α Q.val ∩ (Δ \ {α}) ↔ y ∈ Q.val
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.1.resolve_left h.2.2, fun h => ⟨Or.inr h, Q.property h, fun hy => hαQ (hy ▸ h)⟩⟩
      obtain ⟨B₁, p₁, hB₁, h₁⟩ := ih P (hJQ.trans (Set.subset_insert _ _)) hcP
      obtain ⟨B₂, p₂, hB₂, h₂⟩ := hStep P ⟨α, Set.mem_insert _ _⟩
      refine ⟨B₁ + B₂, max p₁ p₂, add_nonneg hB₁ hB₂, fun a ha w hw R hR hRoot hCone => ?_⟩
      have hαJ : α ∈ Δ \ J.val := ⟨hα, fun h => hαQ (hJQ h)⟩
      have hE : Real.exp (-κ * logNormHom F Ts a.val (j ≫ α)) ≤ Real.exp (-(rate * R)) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ -κ * (aperture * R) := mul_le_mul_of_nonpos_left (hCone α hαJ) (neg_nonpos.mpr hκ.le)
          _ = _ := by dsimp only [rate]; ring
      have h₂' := h₂ a ha w hw R hR hRoot
      change ‖fam.constantTerm P Φ (aG a * w) - fam.constantTerm (fam.removeSimpleRoot P α) Φ (aG a * w)‖ ≤ _ at h₂'
      rw [hPQ] at h₂'
      have hRaise (B : ℝ) (hB : 0 ≤ B) {p : ℕ} (hp : p ≤ max p₁ p₂) :
          B * half a * (1 + R) ^ p ≤ B * half a * (1 + R) ^ max p₁ p₂ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hp) (mul_nonneg hB (Real.sqrt_nonneg _))
      have hA := (h₁ a ha w hw R hR hRoot hCone).trans
        (mul_le_mul_of_nonneg_right (hRaise B₁ hB₁ (le_max_left _ _)) (Real.exp_pos _).le)
      have hB := h₂'.trans
        (mul_le_mul (hRaise B₂ hB₂ (le_max_right _ _)) hE (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg hB₂ (Real.sqrt_nonneg _)) (pow_nonneg (by positivity) _)))
      calc
        _ = ‖(Φ (aG a * w) - fam.constantTerm P Φ (aG a * w)) +
          (fam.constantTerm P Φ (aG a * w) - fam.constantTerm Q Φ (aG a * w))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add hA hB
        _ = _ := by ring
  obtain ⟨B, p, hB, hBound⟩ := hChain _ J subset_rfl rfl
  obtain ⟨C, hC⟩ := ChamberDecay.exists_one_add_pow_mul_exp_neg_le (half_pos hRate) p
  refine ⟨B * max C 0, rate / 2, mul_nonneg hB (le_max_right _ _), half_pos hRate, ?_⟩
  intro a ha w hw R hR hRoot hCone
  calc
    _ ≤ B * half a * (1 + R) ^ p * Real.exp (-(rate * R)) :=
      hBound a ha w hw R hR hRoot hCone
    _ = B * half a * ((1 + R) ^ p * Real.exp (-(rate / 2 * R))) *
        Real.exp (-(rate / 2 * R)) := by
          rw [show -(rate * R) = -(rate / 2 * R) + -(rate / 2 * R) by ring, Real.exp_add]
          ring
    _ ≤ _ := by
      have h := (hC R hR).trans (le_max_left C 0)
      calc
        _ ≤ B * half a * max C 0 * Real.exp (-(rate / 2 * R)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (mul_nonneg hB (Real.sqrt_nonneg _)))
            (Real.exp_pos _).le
        _ = _ := by ring

end Langlands.Global.StandardParabolicFamily
