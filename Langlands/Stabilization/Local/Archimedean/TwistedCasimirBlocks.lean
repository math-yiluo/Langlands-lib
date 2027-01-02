import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Endoscopic Casimir contributions for the three root types in IX.2.4 -/

noncomputable section
namespace Langlands.Stabilization.Local.Archimedean

/-- Coordinate on the one-dimensional dual central quotient after translation
to a solution of the norm condition. The absolute degree of the restricted
dual root is `degree`. For each parameter the indivisible root of the
endoscopic system has degree `base`, and `k` is its multiplicity in the root. -/
structure CasimirFibre where
  orbit : ℕ
  degree : ℕ
  orbit_pos : 0 < orbit
  degree_pos : 0 < degree
  base : rootsOfUnity (orbit * degree) ℂ → ℕ
  k : rootsOfUnity (orbit * degree) ℂ → ℕ
  factor : ∀ s, degree = base s * k s

namespace CasimirFibre

/-- The sum of the index factors times inverse multiplicities in IX.2.4 (5). -/
def weight (F : CasimirFibre) : ℂ := by
  letI : NeZero (F.orbit * F.degree) := ⟨(Nat.mul_pos F.orbit_pos F.degree_pos).ne'⟩
  letI := Fintype.ofFinite (rootsOfUnity (F.orbit * F.degree) ℂ)
  exact ∑ s : rootsOfUnity (F.orbit * F.degree) ℂ,
    (Nat.card (rootsOfUnity (F.base s) ℂ) : ℂ)⁻¹ * (F.k s : ℂ)⁻¹

end CasimirFibre

/-- A type 1 orbit or a pair of types 2 and 3. `c` is the negative length of
the restricted norm root, `x` the value of the norm root on the matching torus. -/
inductive TwistedCasimirBlock where
  | single (α : CasimirFibre) (c x : ℂ)
  | pair (α β : CasimirFibre) (c x : ℂ) (len : α.orbit = 2 * β.orbit)
      (nz : x ≠ 0) (reg : x ≠ 1) (reg' : x ≠ -1)

namespace TwistedCasimirBlock

def kernel (x : ℂ) : ℂ := (1 - x)⁻¹ * (1 - x⁻¹)⁻¹

def ordinary : TwistedCasimirBlock → ℂ
  | .single α c x => c * α.orbit * kernel x
  | .pair α β c x _ _ _ _ => c * α.orbit * kernel x + c * β.orbit * kernel (-x)

def transferred : TwistedCasimirBlock → ℂ
  | .single α c x => c * α.weight * kernel x
  | .pair α β c x _ _ _ _ => 2 * c * kernel (x ^ 2) * α.weight + c * kernel x * β.weight

end TwistedCasimirBlock

/-- Common orbit indexing of the ordinary Casimir function and the inner
endoscopic sum `Xⱼ` at one regular point. For codimension at least two the
expansions are empty. -/
def CasimirExpansion (C X : ℂ) : Prop :=
  ∃ (n : ℕ) (B : Fin n → TwistedCasimirBlock),
    C = ∑ j, (B j).ordinary ∧ X = ∑ j, (B j).transferred

/-- The index sum (5), the orbit comparison (3)–(4) and its sum (2) in IX.2.4. -/
def TwistedCasimirBlocksStatement : Prop :=
  (∀ F : CasimirFibre, F.weight = F.orbit) ∧
  (∀ B : TwistedCasimirBlock, B.transferred = B.ordinary) ∧
  ∀ C X, CasimirExpansion C X → X = C

end Langlands.Stabilization.Local.Archimedean
