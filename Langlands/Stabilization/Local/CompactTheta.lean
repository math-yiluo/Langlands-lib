import Langlands.Stabilization.Local.OrbitalExtension
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # Compact theta on orbital quotients, MW VIII.1.5 -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local
open Endoscopy.SimultaneousTransfer

universe u v w t r

/-- The compact maps for the Levis above a fixed Levi, extended by zero
outside the order relation. On the diagonal the map is the orbital projection. -/
structure CompactSystem {ι : Type w} [PartialOrder ι] (A : ι → Tests.{u,v}) where
  cφ : ∀ L G, (A G).Test →ₗ[ℂ] (A L).Q
  diag : ∀ G, cφ G G = (A G).classOf
  off : ∀ L G, ¬ L ≤ G → cφ L G = 0

namespace CompactSystem

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V)

/-- For the fixed bottom Levi the target `V` is its almost compact orbital quotient. -/
abbrev Row (A : ι → Tests.{u,v}) (V : Type t) [AddCommGroup V] [Module ℂ V] :=
  ∀ G, (A G).Q →ₗ[ℂ] V

/-- The defining recursion VIII.1.5(1). -/
def Recursion (θ : Row A V) : Prop :=
  ∀ G f, θ G ((A G).classOf f) = φ G f - ∑ L ∈ univ.filter (· < G), θ L (C.cφ L G f)

/-- With the diagonal included the recursion is a single summation identity. -/
def Expansion (θ : Row A V) : Prop :=
  ∀ G f, φ G f = ∑ L, θ L (C.cφ L G f)

/-- Linear representatives, to implement the recursion before proving descent. -/
def representative (B : Tests.{u,v}) : B.Q →ₗ[ℂ] B.Test :=
  (B.classOf.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr B.kernel.mkQ_surjective)).choose

/-- One subtraction in VIII.1.5(1), evaluated on representatives. -/
def step (G : ι) (lower : ∀ L, L < G → (A L).Q →ₗ[ℂ] V) : (A G).Q →ₗ[ℂ] V :=
  (φ G - ∑ L, if h : L < G then (lower L h).comp (C.cφ L G) else 0).comp
    (representative (A G))

/-- The compact theta row. The descent theorem below identifies its value
on every test function, independently of the choice of representatives. -/
def compactTheta : Row A V := wellFounded_lt.fix (C.step φ)

/-- The normalized conjugation differences generate the orbital kernel
in the direction required for descent. -/
def Density {Y : ι → Type r} (δ : ∀ G, Y G → Module.End ℂ (A G).Test) : Prop :=
  ∀ G, (A G).kernel ≤ ⨆ y, LinearMap.range (δ G y)

/-- The two conjugation laws with the ambient term subtracted. `q` sums
the test functions attached to proper parabolics with the same Levi. -/
def Conjugation {Y : ι → Type r} (δ : ∀ G, Y G → Module.End ℂ (A G).Test)
    (q : ∀ G, Y G → ∀ K, (A G).Test →ₗ[ℂ] (A K).Test) : Prop :=
  ∀ G y f, φ G (δ G y f) = ∑ K ∈ univ.filter (· < G), φ K (q G y K f) ∧
    ∀ L, L < G → C.cφ L G (δ G y f) =
      ∑ K ∈ univ.filter (· < G), C.cφ L K (q G y K f)

/-- Existence, equivariance and uniqueness on the orbital quotient. -/
def CompactThetaStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V),
    (∀ θ, C.Recursion φ θ ↔ C.Expansion φ θ) ∧
    (∀ θ θ', C.Recursion φ θ → C.Recursion φ θ' → θ = θ') ∧
    ∀ {Y : ι → Type r} (δ : ∀ G, Y G → Module.End ℂ (A G).Test)
      (q : ∀ G, Y G → ∀ K, (A G).Test →ₗ[ℂ] (A K).Test),
    Density (A := A) δ → C.Conjugation φ δ q →
    C.Recursion φ (C.compactTheta φ) ∧
    ∀ G y f, C.compactTheta φ G ((A G).classOf (δ G y f)) = 0

end CompactSystem
end Langlands.Stabilization.Local
