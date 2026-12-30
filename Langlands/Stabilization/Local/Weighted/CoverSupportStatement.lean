import Langlands.Stabilization.Local.Weighted.CoverTestsStatement
import Langlands.Endoscopy.GeometricTransfer.FiniteOrbits

/-! # Rational orbit supports under the two maps of a covering -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- The rational conjugacy saturation of the projected star points. -/
def projected (A : Set (rationalPoints S.G)) : Set (rationalPoints G.G) :=
  {g | ∃ x ∈ A, ∃ u, u⁻¹ * C.proj x * u = g}

/-- The star coordinates of points of `O` lying in the chart. -/
def starPart (O : Set (rationalPoints G.G)) : Set (rationalPoints S.G) :=
  {x | x ∈ C.upstairs ∧ ∃ z : C.Z, z.val * C.proj x ∈ O}

/-- The central coordinates of points of `O` lying in the chart. -/
def centers (O : Set (rationalPoints G.G)) : Set C.Z :=
  {z | ∃ x ∈ C.upstairs, z.val * C.proj x ∈ O}

end CentralCoverChart

/-- The two support bounds and finiteness of the central decomposition of III.3.1. -/
def CoverSupportLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    (∀ A ⊆ C.upstairs, FiniteOrbits (rationalTwist S.α) A →
      C.projected A ⊆ C.proj '' C.upstairs ∧
      FiniteOrbits (rationalTwist G.α) (C.projected A)) ∧
    ((∃ U, C.Representatives U) → (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
      ∀ O, FiniteOrbits (rationalTwist G.α) O →
        (C.centers O).Finite ∧ FiniteOrbits (rationalTwist S.α) (C.starPart O))

#check Langlands.Stabilization.Local.Weighted.CoverSupportLaws

end Langlands.Stabilization.Local.Weighted
