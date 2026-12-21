import Mathlib.Analysis.Meromorphic.Order
import Mathlib.RepresentationTheory.Basic

/-! # Arthur's coefficient from the rank-one conjugation equation -/

noncomputable section

open Classical

namespace Langlands.Stabilization.Local.Weighted

variable {K : Type*} [NontriviallyNormedField K] {G : Type*} [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]

namespace ArthurRho

/-- Solve Arthur (3.2) in the opposite unipotent subgroup. The value one is used
where the equation has no solution. At regular points the solution is unique. -/
def conjugator (N : Subgroup G) (a u : G) (v : N) : G :=
  if h : ∃ n : N, a * (u * v.val) = n.val⁻¹ * (a * u) * n.val then
    h.choose.val
  else 1

/-- The extremal vector after applying the inverse of the conjugator, along
the cocharacter `ν`. The local parameter `z` is near one. -/
def orbitVector (N : Subgroup G) (ν : Kˣ →* G) (Λ : Representation K G V)
    (φ : V) (u : G) (v : N) (z : K) : V :=
  let a := if hz : z ≠ 0 then ν (Units.mk0 z hz) else 1
  Λ (conjugator N a u v)⁻¹ φ

/-- The largest positive pole exponent, or zero for a regular germ. -/
def poleIndex (f : K → V) : ℕ :=
  (-(meromorphicOrderAt f 1).untop₀).toNat

/-- Pole indices for all points of the geometric class of `u` in `M` and
all points of the opposite unipotent subgroup `N`. -/
def poleIndices (M N : Subgroup G) (ν : Kˣ →* G) (Λ : Representation K G V)
    (φ : V) (u : M) : Set ℕ :=
  Set.range fun p : M × N =>
    poleIndex (orbitVector N ν Λ φ (p.1.val * u.val * p.1.val⁻¹) p.2)

end ArthurRho

/-- Arthur's `ρ(β,u)` for the rank-one data of `β`, with extremal weight `ω`
positive on the coroot `βv`. The order supremum is taken before division. -/
def rhoArt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M N : Subgroup G) (ν : Kˣ →* G) (Λ : Representation K G V) (φ : V)
    (ω : E →ₗ[ℝ] ℝ) (βv : E) (u : M) : ℝ :=
  (sSup (ArthurRho.poleIndices M N ν Λ φ u) : ℕ) / ω βv

end Langlands.Stabilization.Local.Weighted
