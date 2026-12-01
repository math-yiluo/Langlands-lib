import Langlands.Global.AdelicConstantTermConeApproximation
import Langlands.Global.AdelicWeakApproximationHeightChange
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction

/-! # Transport of a cone approximation with a change of Iwasawa height -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  AdelicSiegelFactors PositiveRealTorus WavePacketCompactChange

variable {F : Type} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {pQ : Q ⟶ G}
  {K K' : Subgroup (AdelicGroupPoints F G)}
  (hKQ : IsIwasawaCompact pQ K) (hK'Q : IsIwasawaCompact pQ K')
  {T T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (j : T₀ ⟶ T)
  {N n : ℕ} (rho : MatrixRepresentation G (Fin N)) (C : Set (Fin n → ℝ))
  (J : Set (characterLattice T)) (δ : ℝ) (t : ℝ≥0ˣ) (Ω : Set (AdelicGroupPoints F G))

local notation "GA" => AdelicGroupPoints F G
local notation "aG" => positiveMap F G T i T₀ j
local notation "Dhalf" => fun a => Real.sqrt (siegelModulus F G T i ν T₀ j a)
local notation "σ" => adelicLogHeight F G rho

set_option maxHeartbeats 1700000 in
/-- A right translation of a family with a cone approximation admits a cone
approximation for the new Iwasawa height if the height difference has finite range. -/
theorem HasConstantTermConeApproximation.rightTranslate
    (hrho : IsClosedSubgroup rho) {s : GA} {r : ℕ} (u : Fin r → RealCharacterDual F Q)
    (hu : Function.Injective u) (hcover : ∀ g, ∃ l, heightDifference hKQ hK'Q s g = u l)
    (f : (Fin n → ℝ) → GA → ℂ)
    (h : HasConstantTermConeApproximation (i := i) (ν := ν) hKQ j rho C J δ t
      ((fun g => g * s) '' Ω) f) :
    HasConstantTermConeApproximation (i := i) (ν := ν) hK'Q j rho C J δ t Ω
      (fun x g => f x (g * s)) := by
  classical
  obtain ⟨ε, m, B, k, c, V, L, Φ, hε, hc, hL, hshift, hcont, hΦ, herror⟩ := h
  obtain ⟨c', Φ', hc', hshift', hcont', hnorm, hsum⟩ :=
    weakApproximationHeightChange hKQ hK'Q s r u hu hcover n k c V L Φ hc hshift hcont
  obtain ⟨A, hA, hHeight⟩ := exists_adelicLogHeight_mul_le rho hrho (isCompact_singleton (x := s))
  let B' := |B| * A ^ m
  have hB : B ≤ B' := (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hA))
  let e : Fin (k * r) ≃ Fin k × Fin r := finProdFinEquiv.symm
  refine ⟨ε, m, B', k * r, c' ∘ e, fun q => V (e q).1, fun q => L (e q).1, Φ' ∘ e,
    hε, fun q => hc' (e q), fun q => hL (e q).1, fun q => hshift' (e q), fun q => hcont' (e q),
    ?_, ?_⟩
  · intro q x hx z hz a ha w hw
    let g := z * aG a * w
    have hws : w * s ∈ (fun g => g * s) '' Ω := ⟨w, hw, rfl⟩
    have hΦq := hΦ (e q).1 x hx z hz a ha (w * s) hws
    rw [← mul_assoc] at hΦq
    refine (hnorm (e q) x g).trans (hΦq.trans ?_)
    have hσ₀ := zero_le_one.trans (one_le_adelicLogHeight rho (g * s))
    have hσm := pow_le_pow_left₀ hσ₀ (hHeight g s (Set.mem_singleton s)) m
    calc
      B * Dhalf a * σ (g * s) ^ m ≤ |B| * Dhalf a * (A * σ g) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)) hσm
          (pow_nonneg hσ₀ _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      _ = B' * Dhalf a * σ g ^ m := by rw [mul_pow]; dsimp [B']; ring
  · intro x hx z hz a ha w hw R hR hcone
    let g := z * aG a * w
    change ‖f x (g * s) - ∑ q, c' (e q) x * Φ' (e q) x g‖ ≤ _
    rw [Fintype.sum_equiv e _ (fun q => c' q x * Φ' q x g) (fun _ => rfl), hsum]
    have hws : w * s ∈ (fun g => g * s) '' Ω := ⟨w, hw, rfl⟩
    have h' := herror x hx z hz a ha (w * s) hws R hR hcone
    rw [← mul_assoc] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)) (Real.exp_nonneg _))

end Langlands.Global
