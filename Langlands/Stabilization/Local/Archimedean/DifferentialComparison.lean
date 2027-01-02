import Langlands.Stabilization.Local.Archimedean.DifferentialSystem
import Langlands.Stabilization.Local.Archimedean.LaplacianRigidity

/-! # Comparison of two systems of weighted orbital differential equations -/

noncomputable section
namespace Langlands.Stabilization.Local.Archimedean

universe u v w x y b r

namespace DifferentialSystem
variable (S : DifferentialSystem.{u,v,w,x,y})

abbrev Operators := S.Levi → S.Levi → S.Sym → S.Op

/-- Keep the Levi poset, centre, operator ring, functions and test actions.
Replace ordinary weighted orbital integrals by the endoscopic ones. -/
def companion (J : S.Levi → (G : S.Levi) → S.Test G → S.Fun)
    (detect : ∀ G (A : S.Op), (∀ f, A • J G G f = 0) → A = 0) : DifferentialSystem :=
  { S with integral := J, detects := detect }

/-- Data for the Casimir comparison in each proper interval. The normalized
Casimir may be chosen separately for each interval. -/
def ComparisonInputs (δ ε : S.Operators) (radial : S.Sym → S.Op) : Prop :=
  (∀ M z, z ∈ S.centre M → δ M M z = radial z ∧ ε M M z = radial z) ∧
  ∀ M G, M < G → ∃ (C : LaplacianChart.{w,b,r} S.Op) (Ω : S.Sym),
    Ω ∈ S.centre G ∧ radial Ω = C.laplace ∧ ε M G Ω = δ M G Ω ∧
    ∀ z ∈ S.centre G, C.Decays (δ M G z) ∧ C.Decays (ε M G z)

end DifferentialSystem

/-- IX.2.5 for two differential systems over the same torus, with the normal
order rigidity lemma and the inputs from IX.1.3, IX.1.7 and IX.2.4. -/
def DifferentialComparisonStatement : Prop :=
  LaplacianRigidityStatement.{w,b,r} →
  ∀ (S : DifferentialSystem.{u,v,w,x,y})
    (J : S.Levi → (G : S.Levi) → S.Test G → S.Fun)
    (detect : ∀ G (A : S.Op), (∀ f, A • J G G f = 0) → A = 0)
    (δ ε : S.Operators) (radial : S.Sym → S.Op),
    S.SolvesEquations δ → (S.companion J detect).SolvesEquations ε →
    S.ComparisonInputs.{_,_,_,_,_,b,r} δ ε radial →
    ∀ M G, M ≤ G → ∀ z ∈ S.centre G, ε M G z = δ M G z

end Langlands.Stabilization.Local.Archimedean
