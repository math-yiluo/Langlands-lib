import Langlands.Stabilization.Local.Weighted.Expansions.Lattice
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Basic.Real.Sign

/-! # The scalar sums over unordered root bases in MW II.3.2 -/

noncomputable section
open Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u
variable {I : Type}

/-- The integral span of a finite set of roots. -/
def rootLattice (B : Finset (I → ℤ)) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ (B : Set (I → ℤ))

/-- Unordered independent root sets of the specified relative rank. -/
def rootBases (S : Finset (I → ℤ)) (n : ℕ) : Finset (Finset (I → ℤ)) := by
  classical
  exact S.powerset.filter fun B =>
    ∃ α : Fin n → I → ℤ, Permitted S α ∧ Set.range α = (B : Set (I → ℤ))

/-- The part of the sum assigned to a fixed integral lattice. -/
def basesIn (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    Finset (Finset (I → ℤ)) := by
  classical
  exact (rootBases S n).filter fun B => rootLattice B = J

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean volume of the parallelepiped of the vectors `ρ α`. -/
def rootVolume (ρ : (I → ℤ) → E) (B : Finset (I → ℤ)) : ℝ := by
  classical
  exact Real.sqrt (Matrix.gram ℝ (fun α : B => ρ α)).det

/-- The signed volume `m(B,γ) sgn(B,γ)` for the vector family at `γ`.
Here `χ α` evaluates the character `α` on the real space. -/
def basisWeight (χ : (I → ℤ) → Module.Dual ℝ E) (ρ : (I → ℤ) → E)
    (B : Finset (I → ℤ)) : ℝ :=
  rootVolume ρ B * ∏ α ∈ B, Real.sign (χ α (ρ α))

end Volume

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype I]

/-- The logarithmic product, indexed without an ordering. -/
def basisProduct (B : Finset (I → ℤ)) (a : Torus F I) : ℂ :=
  ∏ α ∈ B, (Real.log (residueNormalizedAbsoluteValue F
    ((eval α a : F) - (eval α a : F)⁻¹)) : ℂ)

/-- Full scalar basis sum. The coefficient in II.3.2 is `basisWeight χ ρ`. -/
def basisSum (S : Finset (I → ℤ)) (n : ℕ) (b : Finset (I → ℤ) → ℝ) : Torus F I → ℂ :=
  ∑ B ∈ rootBases S n, (b B : ℂ) • basisProduct F B

/-- Scalar multiplying the orbital generator as printed in II.3.2(5). -/
def classSum (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (b : Finset (I → ℤ) → ℝ) : Torus F I → ℂ :=
  ∑ B ∈ basesIn S n J, (b B : ℂ) • basisProduct F B

/-- Contribution to the inverse expansion in II.3.2(3) including its rank sign. -/
def inverseClassSum (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (b : Finset (I → ℤ) → ℝ) : Torus F I → ℂ :=
  ((-1 : ℂ) ^ n) • classSum F S n J b

end Langlands.Stabilization.Local.Weighted.Expansions
