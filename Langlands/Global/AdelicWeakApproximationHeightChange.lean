import Langlands.Global.AdelicWavePacketCompactCutoffs

/-! # Change of Iwasawa height for the weak approximation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.WavePacketCompactChange

open GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G}
  {K L : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact p L)

local notation "Adele" => AdelicGroupPoints F G
local notation "Param" => RealCharacterParameter F P
local notation "Dual" => RealCharacterDual F P
local notation "imag" => imaginaryParameter F P

/-- A finite height difference converts a translated weak approximant to a finite sum
with the new Iwasawa shift law. The sum is preserved and each basis function has norm
at most that of the corresponding translated original function. -/
def WeakApproximationHeightChangeStatement : Prop :=
  ∀ (s : Adele) (r : ℕ) (u : Fin r → Dual), Function.Injective u →
    (∀ g, ∃ i, heightDifference hK hL s g = u i) →
  ∀ (n k : ℕ) (c : Fin k → (Fin n → ℝ) → ℂ)
    (V : Fin k → Submodule ℝ (Fin n → ℝ)) (T : ∀ q, V q →ₗ[ℝ] Param)
    (Φ : Fin k → (Fin n → ℝ) → Adele → ℂ),
    (∀ q, ContDiff ℝ (⊤ : ℕ∞) (c q)) →
    (∀ q (v : V q) x g, Φ q (x + (v : Fin n → ℝ)) g =
      hK.heightPower (imag (T q v)) g * Φ q x g) →
    (∀ q g, Continuous (fun x => Φ q x g)) →
    ∃ (c' : Fin k × Fin r → (Fin n → ℝ) → ℂ) (Φ' : Fin k × Fin r → (Fin n → ℝ) → Adele → ℂ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c' j)) ∧
      (∀ j (v : V j.1) x g, Φ' j (x + (v : Fin n → ℝ)) g =
        hL.heightPower (imag (T j.1 v)) g * Φ' j x g) ∧
      (∀ j g, Continuous (fun x => Φ' j x g)) ∧
      (∀ j x g, ‖Φ' j x g‖ ≤ ‖Φ j.1 x (g * s)‖) ∧
      ∀ x g, (∑ j, c' j x * Φ' j x g) = ∑ q, c q x * Φ q x (g * s)

set_option maxHeartbeats 900000 in
theorem weakApproximationHeightChange : WeakApproximationHeightChangeStatement hK hL := by
  classical
  intro s r u hu hcover n k c V T Φ hc hshift hcont
  have hproj (q : Fin k) :
      ∃ π : (Fin n → ℝ) →ₗ[ℝ] V q, π.comp (V q).subtype = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (V q).subtype (V q).ker_subtype
  choose π hπ using hproj
  let ell (q : Fin k) (y : Dual) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ((realParameterPairing F P).flip y).comp ((T q).comp (π q))
  let phase (q : Fin k) (y : Dual) (x : Fin n → ℝ) := coefficient y (imag (T q (π q x)))
  have hphase (q : Fin k) (y : Dual) (x : Fin n → ℝ) :
      phase q y x = Complex.exp ((ell q y x : ℂ) * Complex.I) :=
    congrArg Complex.exp (ChamberDecay.complexParameterPairing_imaginaryParameter (T q (π q x)) y)
  have hSmooth (q : Fin k) (y : Dual) : ContDiff ℝ (⊤ : ℕ∞) (phase q y) := by
    rw [show phase q y = _ from funext (hphase q y)]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (ell q y).toContinuousLinearMap.contDiff).mul contDiff_const)
  have hnorm (q : Fin k) (y : Dual) (x : Fin n → ℝ) : ‖phase q y x‖ = 1 := by
    rw [hphase, Complex.norm_exp]
    simp [Complex.mul_re]
  have hcancel (q : Fin k) (y : Dual) (x : Fin n → ℝ) :
      phase q y x * phase q (-y) x = 1 := by
    simp only [phase, coefficient, map_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let c' (j : Fin k × Fin r) (x : Fin n → ℝ) := c j.1 x * phase j.1 (u j.2) x
  let Φ' (j : Fin k × Fin r) (x : Fin n → ℝ) (g : Adele) :=
    if heightDifference hK hL s g = u j.2 then phase j.1 (-u j.2) x * Φ j.1 x (g * s) else 0
  refine ⟨c', Φ', fun j => (hc j.1).mul (hSmooth j.1 _), ?_, ?_, ?_, ?_⟩
  · intro j v x g
    by_cases hg : heightDifference hK hL s g = u j.2
    · have hπv : π j.1 (v : Fin n → ℝ) = v := LinearMap.congr_fun (hπ j.1) v
      have hadd : phase j.1 (-u j.2) (x + (v : Fin n → ℝ)) =
          phase j.1 (-u j.2) x * coefficient (-u j.2) (imag (T j.1 v)) := by
        simp only [phase, coefficient, map_add, hπv, LinearMap.add_apply, Complex.exp_add]
      have hh : hK.height (g * s) = u j.2 + hL.height g := sub_eq_iff_eq_add.mp hg
      have hheight : coefficient (-u j.2) (imag (T j.1 v)) * hK.heightPower (imag (T j.1 v)) (g * s) =
          hL.heightPower (imag (T j.1 v)) g := by
        simp only [coefficient, IsIwasawaCompact.heightPower, hh, ← Complex.exp_add, ← map_add,
          neg_add_cancel_left]
      simp only [Φ', hg, ite_true, hadd, hshift]
      rw [mul_assoc, ← mul_assoc (coefficient _ _) (hK.heightPower _ _) _, hheight]
      ac_rfl
    · simp [Φ', hg]
  · intro j g
    by_cases hg : heightDifference hK hL s g = u j.2
    · simp only [Φ', hg, ite_true]
      exact (hSmooth j.1 (-u j.2)).continuous.mul (hcont j.1 (g * s))
    · simp only [Φ', hg, ite_false]
      exact continuous_const
  · intro j x g
    by_cases hg : heightDifference hK hL s g = u j.2
    · simp [Φ', hg, hnorm]
    · simp [Φ', hg]
  · intro x g
    obtain ⟨i, hi⟩ := hcover g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp only [c', Φ', hi, ite_true]
      rw [mul_assoc, ← mul_assoc (phase q (u i) x), hcancel, one_mul]
    · intro j _ hj
      have hne : heightDifference hK hL s g ≠ u j := fun h => hj (hu (h.symm.trans hi))
      simp [Φ', hne]
    · simp

end Langlands.Global.WavePacketCompactChange
