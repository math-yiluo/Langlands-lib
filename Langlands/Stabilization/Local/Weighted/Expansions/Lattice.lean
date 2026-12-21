import Langlands.Endoscopy.Weighted.LogGerm
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Data.Fintype.Pi

/-! # Lattice classes and spaces of logarithmic germs on a split component -/

noncomputable section
open Filter Topology MeasureTheory Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u
variable {I : Type} {n : ℕ}

/-- The integral lattice of a list of roots in split coordinates. -/
def lattice (α : Fin n → I → ℤ) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ (Set.range α)

/-- The distinct lattices obtained from `n` independent roots of `S`.
The required length is the relative rank, even for a system that does not span. -/
def classes (S : Finset (I → ℤ)) (n : ℕ) : Finset (Submodule ℤ (I → ℤ)) := by
  classical
  exact (Finset.univ.filter (fun α : Fin n → S => Permitted S (Subtype.val ∘ α))).image
    (fun α => lattice (Subtype.val ∘ α))

/-- Relative roots selected by the integral lattice `J`. -/
def rootsIn (S : Finset (I → ℤ)) (J : Submodule ℤ (I → ℤ)) : Finset (I → ℤ) := by
  classical
  exact S.filter (· ∈ J)

/-- Absolute roots whose restrictions belong to `J`, including those restricting to zero. -/
def absoluteRootsIn {R : Type*} (roots : Finset R) (res : R → I → ℤ)
    (J : Submodule ℤ (I → ℤ)) : Finset R := by
  classical
  exact roots.filter fun β => res β ∈ J

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype I]

/-- Eventual equality at one up to a Haar-null set, independent of the ambient root system. -/
def atOne (I : Type) [Fintype I] : Filter (Torus F I) := by
  letI := borel (Torus F I)
  letI : BorelSpace (Torus F I) := ⟨rfl⟩
  exact 𝓝 1 ⊓ ae (Measure.haar (G := Torus F I))

/-- Pass from total representatives to germs of almost everywhere defined functions. -/
def germ (I : Type) [Fintype I] : (Torus F I → ℂ) →ₗ[ℂ] Germ (atOne F I) ℂ where
  toFun := Germ.ofFun
  map_add' := Germ.coe_add
  map_smul' := Germ.coe_smul

/-- The space of logarithmic products before passing to germs. -/
def representatives (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    Submodule ℂ (Torus F I → ℂ) :=
  Submodule.span ℂ {f | ∃ α : Fin n → I → ℤ, Permitted S α ∧ lattice α = J ∧ f = monomial α}

/-- The space `U_J` of II.3.1. Distinct products need not be independent. -/
def U (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
    Submodule ℂ (Germ (atOne F I) ℂ) :=
  (representatives F S n J).map (germ F I)

end Langlands.Stabilization.Local.Weighted.Expansions
