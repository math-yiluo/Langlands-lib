import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # The invariant germ expansion from the weighted orbital expansion -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
  (I : InvariantInputs L) (D : GermCentre M)
  (A : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
  (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y)

/-- On the actual almost compact tests, expand each lower row with the
same germ representatives. The indices in the inner sum label the same
ambient Levi as the outer correction index. -/
def LowerGermRecursion : Prop :=
  ∃ p : ∀ k, (A k).Λ → I.Λ,
    (∀ k j, Set.range ((A k).levis j).upper.L.chart.j =
      Set.range (I.levis (p k j)).upper.L.chart.j) ∧
    ∀ (l : I.Λ) (f : X.tests.Test), ∀ᶠ x in D.near (equisingularSupport L),
      ∀ hx : x ∈ sourceGeom M,
        I.lower l ⟨x, hx⟩ (I.φ l f) =
          ∑ k, ∑ j : (A k).Λ with p k j = l, (A k).lower j (u k x) ((A k).φ j f)

/-- Weighted orbital expansion on representatives, before subtracting the
proper Levi corrections in the invariant recursion. -/
def RawOrbitalExpansion (U : GermCentre X) (g : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  LinearMap.range g ≤ supportedOn X.tests U.index {U.c} ∧
  ∀ f : X.tests.Test, ∀ᶠ x in D.near (equisingularSupport L), ∀ hx : x ∈ sourceGeom M,
    I.J ⟨x, hx⟩ f = g x (X.tests.classOf f) + ∑ k, (A k).J (u k x) f

def invariantProperTerms : Dist M.tests →ₗ[ℂ] Dist X.tests :=
  ∑ k, (A k).row.comp (u k)

end

/-- The same top and proper germ representatives work for the raw and
invariant rows under the compatible lower expansions. -/
def InvariantGermRecursionStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (I : InvariantInputs L) (D : GermCentre M) (U : GermCentre X)
    (A : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y),
    LowerGermRecursion I D A u →
    ∀ g, (RawOrbitalExpansion I D A u U g ↔
      WeightedExpansion M.tests X.tests (D.near (equisingularSupport L)) U.index {U.c}
        I.integral (invariantProperTerms I A u) g) ∧
    ∀ P : Dist M.tests →ₗ[ℂ] Dist X.tests, invariantProperTerms I A u =ᶠ[D.near (equisingularSupport L)]
      (I.integral.comp D.ordinary + P : Dist M.tests →ₗ[ℂ] Dist X.tests) →
      (RawOrbitalExpansion I D A u U g ↔ D.Expansion U (equisingularSupport L) I.integral P g)

end Langlands.Stabilization.Ordinary.Local
