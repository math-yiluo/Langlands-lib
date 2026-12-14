import Langlands.Global.GeneralLinearResidualTwoBlockSpectrum
import Langlands.Representation.Unramified.TwoBlockHeckeEigenfunction

/-! # Local normalized induction along the centred two-block line -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Global.GeneralLinearResidual

open Langlands.Unramified Langlands.Correspondence Langlands.GeneralLinear Langlands.RankinSelberg
open Langlands.GodementJacquet.TwoBlock

variable (r t : ℕ)

/-- The two ranks in the predecessor convention for spherical Hecke algebras. -/
abbrev twoBlockDegrees (i : Fin 2) : ℕ := if i = 0 then r else t

theorem twoBlockDegrees_sum : ∑ i, (twoBlockDegrees r t i + 1) = (r + t + 1) + 1 := by
  simp [Fin.sum_univ_two, twoBlockDegrees]
  omega

theorem twoBlockDegrees_rank (i : Fin 2) : twoBlockDegrees r t i + 1 = 1 * twoBlockRanks r t i := by
  simp only [twoBlockDegrees, twoBlockRanks, one_mul]
  split <;> rfl

variable (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ) (z : ℂ)

/-- Retain the ordering within each block of the spectral family. -/
def twoBlockBaseTuple (i : Fin 2) : Fin (twoBlockDegrees r t i + 1) → ℂˣ :=
  a i ∘ finCongr (twoBlockDegrees_rank r t i)

/-- Value of the centred twist on a determinant of valuation one. -/
def twoBlockLinePhase (i : Fin 2) : ℂˣ :=
  Units.mk0 (Complex.exp (-(Real.log q : ℂ) * (z * twoBlockDirection r t i))) (Complex.exp_ne_zero _)

local notation "B" => succBlockShape (twoBlockDegrees r t) (twoBlockDegrees_sum r t)

/-- The ordered tuple matching the numbering of the local parabolic. -/
def twoBlockLineTuple : Fin ((r + t + 1) + 1) → ℂˣ :=
  (fun j : (B).Index => twoBlockLinePhase r t q z j.1 * twoBlockBaseTuple r t a j.1 j.2) ∘
    (B).indexEquiv.symm

private theorem comp_symm_at {X Y : Type} (e : X ≃ Y) (f : X → ℂˣ) (x : X) :
    (f ∘ e.symm) (e x) = f x := congrArg f (e.symm_apply_apply x)

theorem twoBlockLineTuple_block (i : Fin 2) :
    Eigenvalues.ofTuple (fun j => twoBlockLineTuple r t a q z ((B).index i j)) =
      Eigenvalues.scale (twoBlockLinePhase r t q z i) (Eigenvalues.ofTuple (twoBlockBaseTuple r t a i)) := by
  rw [Eigenvalues.scale_ofTuple]
  congr 1
  funext j
  change twoBlockLineTuple r t a q z ((B).indexEquiv ⟨i, j⟩) = _
  unfold twoBlockLineTuple
  rw [comp_symm_at]

theorem ofTuple_twoBlockLineTuple :
    Eigenvalues.ofTuple (twoBlockLineTuple r t a q z) = twoBlockLineEigenvalues r t a q z := by
  let e : (B).Index ≃ (Σ i, Fin (1 * twoBlockRanks r t i)) :=
    Equiv.sigmaCongrRight (fun i => finCongr (twoBlockDegrees_rank r t i))
  let f (j : Σ i, Fin (1 * twoBlockRanks r t i)) := a j.1 j.2 * twoBlockLinePhase r t q z j.1
  have he : twoBlockLineTuple r t a q z = f ∘ ((B).indexEquiv.symm.trans e) := by
    funext j
    exact mul_comm _ _
  apply Sym.ext
  change (List.ofFn (twoBlockLineTuple r t a q z) : Multiset ℂˣ) = Finset.univ.val.map f
  rw [he, ← Fin.univ_val_map, ← Multiset.map_map, Multiset.map_univ_val_equiv]

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation:max "Gₚ" n:max => GeneralLinear (n + 1) F.Carrier
local notation:max "χ" i:max => F.canonicalTopologicalData.determinantUnramifiedCharacter
  (twoBlockDegrees r t i + 1) (twoBlockLinePhase r t q z i)

/-- A spherical function whose parabolic restriction consists of a half modulus,
the two centred twists and a function spherical in each Levi argument. -/
def IsTwoBlockLineSection (b : Gₚ (r + t + 1) → ℂ) : Prop :=
  (∀ g (k : sphericalOpenSubgroup F (r + t + 1)), b (g * k.val) = b g) ∧
  ∃ C : Gₚ r → Gₚ t → ℂ,
    (∀ (L : (B).Levi F.Carrier) (x : Matrix (Fin (r + 1)) (Fin (t + 1)) F.Carrier),
      b (parabolicPoint (twoBlockDegrees_sum r t) (L, x)) =
        (F.canonicalTopologicalData.leviHalfModulus B L : ℂ) *
          ((χ 0 (L 0) : ℂ) * (χ 1 (L 1) : ℂ) * C (L 0) (L 1))) ∧
    (∀ d, IsSphericalHeckeEigenfunction F r (Eigenvalues.ofTuple (twoBlockBaseTuple r t a 0))
      (fun c => C c d)) ∧
    (∀ c, IsSphericalHeckeEigenfunction F t (Eigenvalues.ofTuple (twoBlockBaseTuple r t a 1)) (C c))

private theorem eigen_const {n : ℕ} {s : Eigenvalues (n + 1)} {b : Gₚ n → ℂ}
    (hb : IsSphericalHeckeEigenfunction F n s b) (c : ℂ) :
    IsSphericalHeckeEigenfunction F n s (fun g => c * b g) :=
  ⟨fun g k => congrArg (c * ·) (hb.1 g k), fun x => (hb.2 x).const_mul c⟩

theorem IsTwoBlockLineSection.eigenfunction {b : Gₚ (r + t + 1) → ℂ}
    (hb : IsTwoBlockLineSection r t a q z F b) :
    IsSphericalHeckeEigenfunction F (r + t + 1) (twoBlockLineEigenvalues r t a q z) b := by
  obtain ⟨hk, C, hp, h₀, h₁⟩ := hb
  rw [← ofTuple_twoBlockLineTuple]
  refine isSphericalHeckeEigenfunction_twoBlock F (twoBlockDegrees_sum r t) _ _ hk
    (fun c d => (χ 0 c : ℂ) * (χ 1 d : ℂ) * C c d) hp ?_ ?_
  · intro d
    rw [twoBlockLineTuple_block]
    simp_rw [mul_assoc]
    exact (eigen_const F (h₀ d) (χ 1 d : ℂ)).determinant _
  · intro c
    rw [twoBlockLineTuple_block]
    simp_rw [mul_assoc]
    exact eigen_const F ((h₁ c).determinant (twoBlockLinePhase r t q z 1)) (χ 0 c : ℂ)

end Langlands.Global.GeneralLinearResidual
