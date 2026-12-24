import Langlands.Stabilization.Local.Weighted.Statements
import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport
import Langlands.Endoscopy.SimultaneousTransfer.SourceCutoff

/-! # The ordinary term over an equisingular class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

/-- A rational class, or a stable class for the inner case, with ambient
connected centralizers contained in the Levi. -/
def EquisingularClass (L : SourceLevi X M) (st : Bool) (O : Set (rationalPoints M.G)) : Prop :=
  (∃ p ∈ O, ∀ q, q ∈ O ↔ if st then geometricConjugate M.α p q
    else (rationalTwist M.α).IsConjugate ⊤ p q) ∧
  ∀ p ∈ O, TwistedSemisimple M.α p ∧
    ∃ (S : SemisimpleModel X.α (L.L.chart.j p)) (j : identityComponent S.Z ⟶ M.G),
      j ≫ L.L.levi ≫ L.L.incl = identityComponentι S.Z ≫ S.i

/-- Clopen rationally invariant neighborhoods of the entire support above `O`.
For stable rows use neighborhoods saturated on the regular stable classes. -/
structure RowNeighborhood (M : SourceSpace F) (O : Set (rationalPoints M.G)) (st : Bool)
    extends OrbitCut (rationalTwist M.α) where
  contains : overSemisimple M.α O ⊆ carrier
  stable : st = true → ∀ p q : Regular M.α, geometricConjugate M.α p.val q.val →
    (p.val ∈ carrier ↔ q.val ∈ carrier)

/-- Linear combinations of the indicated regular rows inside the neighborhood. -/
def nearbySpan (L : SourceLevi X M) {O : Set (rationalPoints M.G)} {st : Bool}
    (r : Regular M.α → Dist M.tests) (U : RowNeighborhood M O st) : Submodule ℂ (Dist M.tests) :=
  Submodule.span ℂ (r '' {p | p ∈ L.L.regular ∧ p.val ∈ U.carrier})

/-- The finite rank ordinary Shalika germ, tested only on the indicated
ambient-regular rows. -/
def OrdinaryOnRows (L : SourceLevi X M) (st : Bool) (O : Set (rationalPoints M.G))
    (r : Regular M.α → Dist M.tests) (g : Dist M.tests →ₗ[ℂ] Dist M.tests) : Prop :=
  LinearMap.range g ≤ sourceOver M O ∧ FiniteDimensional ℂ (LinearMap.range g) ∧
    ∀ f : M.tests.Q, ∃ U : RowNeighborhood M O st,
      ∀ p ∈ L.L.regular, p.val ∈ U.carrier → g (r p) f = r p f

/-- Near each equisingular class the only surviving contribution is the
ordinary Levi germ. Each test and each integral can require a different cut. -/
def EquisingularExpansion (L : SourceLevi X M) (st : Bool) (r : Regular M.α → Dist M.tests)
    (rows : Set (Dist M.tests →ₗ[ℂ] Dist X.tests)) : Prop :=
  ∀ O, EquisingularClass L st O →
    ∃ g, OrdinaryOnRows L st O r g ∧ ∀ I ∈ rows, ∀ f : X.tests.Q,
      ∃ U : RowNeighborhood M O st, ∀ p ∈ L.L.regular, p.val ∈ U.carrier →
        I (r p) f = I (g (r p)) f

end Langlands.Stabilization.Local.Weighted
