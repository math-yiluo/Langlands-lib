import Langlands.Endoscopy.GenericIntertwining.ArthurLine
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient
import Langlands.Endoscopy.GenericIntertwining.ClassicalMaximal

/-! # The graded Shahidi scalar and the additive character in its Weyl constant -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped Topology

universe u

/-- A gamma function with its positive adjoint grade. The function is already
specialized to a representation and an additive character. -/
structure ShahidiGrade where
  weight : ℕ
  positive : 0 < weight
  gamma : ℂ → ℂ

def ShahidiGrade.eval (a : ShahidiGrade) (s : ℂ) : ℂ := a.gamma (a.weight * s)

variable {κ : Type u} {lam lamBar sign : κ → ℂˣ}

theorem RankOneFields.factor_mul (h : ∀ k, lamBar k = sign k * lam k)
    (r : RankOneFields κ) : r.factor lamBar = r.factor sign * r.factor lam := by
  cases r with
  | sl k => exact h k
  | su k e =>
    simp only [factor, h, mul_pow, mul_inv]
    exact mul_mul_mul_comm ..

namespace ArthurLine

variable (x : ArthurLine κ)

theorem weyl_mul (h : ∀ k, lamBar k = sign k * lam k) :
    x.weyl lamBar = x.weyl sign * x.weyl lam := by
  unfold weyl
  induction x.roots with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.prod_cons, RankOneFields.factor_mul h, ih]
    exact mul_mul_mul_comm ..

/-- In (S1) the Weyl constant and every gamma function use the character
of the chosen pinning. In (S1′) both use the conjugate character for the
opposite pinning. The slope `d` reparametrizes the maximal step. -/
def shahidi (lam : κ → ℂˣ) (g : List ShahidiGrade) (d z : ℂ) : ℂ :=
  (x.weyl lam : ℂ)⁻¹ * (g.map (fun a => a.eval (d * z))).prod

/-- At the same Shahidi lift, keep the gamma product at the conjugate
character and change only the Weyl constant, as in (S2′). -/
theorem discrepancy (h : ∀ k, lamBar k = sign k * lam k)
    (g : List ShahidiGrade) (d z : ℂ) :
    x.shahidi lam g d z = (x.weyl sign : ℂ) * x.shahidi lamBar g d z := by
  unfold shahidi
  rw [x.weyl_mul h, Units.val_mul, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Units.ne_zero _), one_mul]

/-- Given (S1′), the mixed formula (S2′) holds on a test with nonzero
source germ exactly when the product of the field discrepancies is one. -/
theorem mixed_iff (h : ∀ k, lamBar k = sign k * lam k)
    {g : List ShahidiGrade} {d s : ℂ} {A B : ℂ → ℂ}
    (hA : ∃ᶠ z in 𝓝[≠] s, A z ≠ 0)
    (h₁ : LocalCoefficientGerm (x.shahidi lamBar g d) A B s) :
    LocalCoefficientGerm (x.shahidi lam g d) A B s ↔ x.weyl sign = 1 := by
  constructor
  · intro h₂
    obtain ⟨z, hz, h₁z, h₂z⟩ := (hA.and_eventually (h₁.and h₂)).exists
    unfold LocalCoefficientAt at h₁z h₂z
    rw [x.discrepancy h, mul_assoc, h₁z] at h₂z
    exact Units.ext (mul_right_cancel₀ hz (h₂z.trans (one_mul _).symm))
  · intro hu
    filter_upwards [h₁] with z hz
    rw [x.discrepancy h, hu, Units.val_one, one_mul]
    exact hz

/-- The first grade uses a tensor factor over the extension, the second
a factor over the base. Allow an extra common unit `c` in the Weyl and
first gamma factors, as in the comparison of Arthur normalizers. -/
theorem shahidi_maximal (a : ClassicalMaximal) (c : ℂˣ) (d : ℂ) (hd : d ≠ 0)
    (γ₁ γ₂ : ℂ → ℂ) (hw : x.weyl lam = c * a.weyl)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), γ₁ (d * z) =
      (c : ℂ) * (a.lambda₀ : ℂ) * a.tensor.gamma (d * z))
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), γ₂ (2 * (d * z)) = a.second.gamma (2 * (d * z))) :
    x.shahidi lam [⟨1, by decide, γ₁⟩, ⟨2, by decide, γ₂⟩] d =ᶠ[𝓝[≠] 0]
      (a.step d hd).coefficient := by
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  rw [ClassicalMaximal.coefficient, Units.val_div_eq_div_val]
  simp only [shahidi, hw, Units.val_mul, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ShahidiGrade.eval, Nat.cast_one, Nat.cast_ofNat, one_mul,
    hz₁, hz₂, div_eq_mul_inv, mul_inv]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_right_comm _ (a.weyl : ℂ)⁻¹,
    inv_mul_cancel₀ (Units.ne_zero c), one_mul]
  ring

end ArthurLine

end Langlands.Endoscopy.GenericIntertwining
