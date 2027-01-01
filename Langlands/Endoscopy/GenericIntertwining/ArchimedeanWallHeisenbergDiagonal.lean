import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors

/-! # Compact diagonal elements of unitary flag Levis -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Shimura Langlands.Shimura.KottwitzDual
open ClassicalTits ClassicalForm SelfDualBlocks
open scoped _root_.Matrix Classical ComplexConjugate

variable {N : ℕ}

/-- Value of the orbit cocharacter on one position. -/
def orbitValue (i : Fin N) (z : ℂˣ) (j : Fin N) : ℂˣ :=
  z ^ (axis i j + axis i.rev j)

theorem orbitValue_rev (i : Fin N) (z : ℂˣ) (j : Fin N) :
    orbitValue i z j.rev = orbitValue i z j := by
  have h : j.rev = i ↔ j = i.rev := ⟨fun e => by rw [← e,Fin.rev_rev],
    fun e => by rw [e,Fin.rev_rev]⟩
  simp [orbitValue,axis_apply,h,add_comm]

theorem compactCoordinate_eq (i : Fin N) (z : ℂˣ) :
    compactCoordinate i z = Matrix.diagonal (fun j : Fin N => (orbitValue i z j : ℂ)) := by
  have he (x : Lattice N) (j : Fin N) : exponent .linear x j = x j := by
    simp [exponent, j.isLt]
  change Matrix.diagonal (fun j : Fin N => (z : ℂ) ^ exponent .linear (axis i + axis i.rev) j) = _
  simp only [he, Pi.add_apply, orbitValue, Units.val_zpow_eq_zpow_val]

/-- A reversal-invariant diagonal of unit length preserves the unitary form
and belongs to the compact part of the zero Levi for every self-dual flag. -/
theorem compact_diagonal (lab : Fin N → ℤ) (hl : IsSelfDual lab)
    (v : Fin N → ℂˣ) (hr : ∀ j, v j.rev = v j) (hv : ∀ j, ‖(v j : ℂ)‖ = 1) :
    ∃ g : (unitaryFlag lab hl).pair.zeroLeviSubgroup,
      g.val ∈ (unitaryReal N).maximalCompact ∧
      g.val.val.val = Matrix.diagonal (fun j => (v j : ℂ)) := by
  let d := monomial (Equiv.refl _) v
  have hd : d.val = Matrix.diagonal (fun j => (v j : ℂ)) := by
    ext i j
    change (if i = j then (v j : ℂ) else 0) = _
    by_cases h : i = j <;> simp [h]
  have hc (j : Fin N) : star (v j : ℂ) * (v j : ℂ) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    simp
  have hu : d ∈ QuasiSplitUnitary.groupOf Complex.conjAe N := by
    rw [QuasiSplitUnitary.mem_groupOf_iff_conjTranspose Complex.conjAe (by ext z; exact star_star z)]
    change d.valᴴ * (signedAntidiagonalUnit N ℂ).val * d.val = (signedAntidiagonalUnit N ℂ).val
    rw [hd, Matrix.diagonal_conjTranspose, signedAnti_monomial]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, monomial_apply]
    change (_ * (if i = j.rev then _ else _) * _) = _
    by_cases e : i = j.rev
    · subst i
      have hs (a : Fin N) : star (fun k => (v k : ℂ)) a = star (v a : ℂ) := rfl
      simp only [Fin.revPerm_apply, ite_true, hs, hr]
      rw [mul_right_comm, hc, one_mul]
    · simp [e]
  let g : QuasiSplitUnitary.groupOf Complex.conjAe N := ⟨d,hu⟩
  have hk : g ∈ (unitaryReal N).maximalCompact := by
    rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self]
    change d.valᴴ * d.val = 1
    rw [hd, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext hc)).trans Matrix.diagonal_one
  have hm : g ∈ (unitaryFlag lab hl).pair.leviSubgroup := by
    rw [(unitaryFlag lab hl).mem_levi_iff_of_scalar (unitary_scalar lab hl)]
    intro i j h
    change d.val i j = 0
    rw [hd, Matrix.diagonal_apply_ne _ (fun e => h (congrArg lab e))]
  exact ⟨⟨g,hm,fun χ hχ => (unitaryFlag lab hl).pair.sq_eq_one_of_mem_maximalCompact
    χ hχ ⟨g,hm⟩ hk⟩,hk,hd⟩

theorem compactCoordinate_exists (lab : Fin N → ℤ) (hl : IsSelfDual lab)
    (i : Fin N) {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ g : (unitaryFlag lab hl).pair.zeroLeviSubgroup,
      g.val ∈ (unitaryReal N).maximalCompact ∧ g.val.val.val = compactCoordinate i z := by
  rw [compactCoordinate_eq]
  exact compact_diagonal lab hl (orbitValue i z) (orbitValue_rev i z)
    (fun j => by simp [orbitValue, Units.val_zpow_eq_zpow_val, norm_zpow, hz])

open SplitBC SplitBC.LeviBlocks
open Langlands.Endoscopy.Real (conjAe_mul_self)

variable {b : Family} {n : ℕ} {c : EvenOrthogonal.Cuts n}
  {g : c.Blocks ℂ} {h : QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last))}
  {i : Index b n} {z : ℂˣ}

/-- Restrict the ambient compact coordinate to the left blocks and the
residual block of the standard unitary Levi. -/
theorem compactCoordinate_blocks
    (hp : (unitaryLeviEquiv b c (g,h)).val.val.val = compactCoordinate i z) :
    (∀ k : c.ends, (g k).val = Matrix.diagonal fun x =>
      (orbitValue i z (blockPos b c k x) : ℂ)) ∧
    h.val.val = Matrix.diagonal fun x => (orbitValue i z (middlePos b c x) : ℂ) := by
  rw [compactCoordinate_eq] at hp
  change (QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c
    (g,h.val)).val = _ at hp
  constructor
  · intro k
    ext x y
    rw [← QuasiSplitUnitary.Levi.insertBlocks_left Complex.conjAe conjAe_mul_self b c
      (g,h.val) k x y, hp]
    simp only [Matrix.diagonal_apply, (blockPos_injective' c k).eq_iff]
  · ext x y
    rw [← QuasiSplitUnitary.Levi.insertBlocks_middle Complex.conjAe conjAe_mul_self b c
      (g,h.val) x y, hp]
    simp only [Matrix.diagonal_apply, (middlePos_injective c).eq_iff]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
