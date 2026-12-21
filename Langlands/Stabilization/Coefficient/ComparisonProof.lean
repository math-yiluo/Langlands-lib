import Langlands.Stabilization.Coefficient.Comparison
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Stabilization.Coefficient.AutomorphismsProof
import Langlands.Stabilization.Coefficient.ArthurDeterminantProof
import Langlands.Endoscopy.Data.OutProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Proof of the comparison of the MW, Arthur and KS coefficients -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

universe u

/-- A positive rational `i` equals `ξ q i` for natural numbers `ξ, q` exactly when both are
one. -/
private theorem eq_mul_self_iff (i a : ℚ) (x q : ℕ) (hi : 0 < i)
    (h : a = (x : ℚ) * q * i) : i = a ↔ x = 1 ∧ q = 1 := by
  rw [h, ← Nat.cast_mul]
  constructor
  · intro he
    have h1 := mul_right_cancel₀ hi.ne' (he.symm.trans (one_mul _).symm)
    have h2 : x * q = 1 := by exact_mod_cast h1
    exact ⟨Nat.dvd_one.mp ⟨q, h2.symm⟩, Nat.dvd_one.mp ⟨x, h2.symm.trans (Nat.mul_comm x q)⟩⟩
  · rintro ⟨rfl, rfl⟩
    simp

set_option maxHeartbeats 2200000 in
/-- The comparison follows from the fixed-centre coordinates, finiteness of the localization
kernels, the central index rewritings, the automorphism indices, the determinant formula and
the kernel of `Aut → Out`. -/
private theorem comparison_of (coordinates : FixedCoordinatesStatement.{u})
    (finiteness : KerOneStatement) (indices : DeltaStatement.{u})
    (auto : AutomorphismIndicesStatement.{u}) (determinant : ArthurDeterminantStatement.{u})
    (outer : OutKernelStatement.{u}) :
    MWArthurCoefficientStatement.{u} := by
  intro W _ _ F _ _ L a D A hL hD
  dsimp only
  obtain ⟨_, _, _, hG, hH, _, uPos, vPos, κPos⟩ := coordinates A
  obtain ⟨_, _, _, _, tPos, bPos, iPos, _, hδ⟩ := indices A
  obtain ⟨_, _, _, _, hAut, hBar, hq, aPos, cPos, barPos, qPos, hFin⟩ := auto A hL hD
  obtain ⟨_, xPos, jPos, hj, _, hjiff, hs⟩ := determinant A
  have gPos : 0 < A.G.kernelOrder := by
    have := (finiteness _ A.G.smooth).1
    exact Nat.card_pos
  have hPos : 0 < A.H.kernelOrder := by
    have := (finiteness _ A.H.smooth).1
    exact Nat.card_pos
  have oPos : 0 < Nat.card D.Out := Nat.card_pos
  have kPos : 0 < k A := by unfold k; positivity
  have hm : mwCoefficient A = (j A)⁻¹ * (barredAutOrder D : ℚ)⁻¹ * k A *
      (barredCentreOrder D : ℚ)⁻¹ := by
    rw [mwCoefficient, hBar, hδ, Nat.cast_mul]
    field_simp
  have mPos : 0 < mwCoefficient A := by rw [hm]; positivity
  have arPos : 0 < arthurCoefficient A := by unfold arthurCoefficient; positivity
  have hks : ksCoefficient A = j A * mwCoefficient A := by
    rw [ksCoefficient, ksAmbient, mwCoefficient, hAut, Nat.cast_mul, delta, hG, hH]
    change (Nat.card _ : ℚ) / A.G.kernelOrder * _ * _ * _ *
      ((Nat.card _ : ℚ) / A.H.kernelOrder)⁻¹ = _
    rw [k]
    field_simp
  have ha : arthurCoefficient A = ((kappaRestriction A.θ).range.index : ℚ) * centralDefect D *
      mwCoefficient A := by
    rw [arthurCoefficient, hm, hq, Nat.cast_mul, hj]
    field_simp
  have hqa : (centralDefect D : ℚ) * ksCoefficient A =
      (componentOrder (kappaG L) : ℚ) * arthurCoefficient A := by
    rw [hks, ha, hj]
    ring
  have hx : (kappaRestriction A.θ).range.index = 1 ↔ Function.Surjective (kappaRestriction A.θ) :=
    Subgroup.index_eq_one.trans MonoidHom.range_eq_top
  have he : mwCoefficient A = arthurCoefficient A ↔
      Function.Surjective (kappaRestriction A.θ) ∧ centralDefect D = 1 := by
    rw [← hx]
    exact eq_mul_self_iff _ _ _ _ mPos ha
  refine ⟨kPos, mPos, arPos, hks.symm ▸ mul_pos jPos mPos, hm, hks, ha, hqa, he, ?_⟩
  intro hz hd
  have q1 : centralDefect D = 1 := by
    unfold centralDefect
    apply Subgroup.relIndex_eq_one.mpr
    rw [outer L a D hL, hz]
    exact sup_le_sup le_rfl inf_le_left
  have har := he.mpr ⟨(hs hd).1, q1⟩
  exact ⟨har, by rw [← har, hks, ← hjiff.mpr (hs hd).1, inv_mul_cancel_left₀ jPos.ne'],
    by rw [← har, hks, inv_mul_cancel_left₀ jPos.ne']⟩

/-- Mœglin–Waldspurger VI.6.2, Arthur (3.2.4) and Kottwitz–Shelstad p. 115: the central-index
formula for the MW coefficient, `ι_KS = j i`, `ι = ξ q i`, `q ι_KS = c_κ ι`, the criterion
`i = ι ↔ (restriction surjective ∧ q = 1)` and its specialization for a Galois-fixed centre. -/
theorem mwArthurCoefficient : MWArthurCoefficientStatement.{u} :=
  comparison_of fixedCoordinates kerOneFacts deltaFacts automorphismIndices arthurDeterminant
    outKernel_eq

end Langlands.Stabilization.Coefficient
