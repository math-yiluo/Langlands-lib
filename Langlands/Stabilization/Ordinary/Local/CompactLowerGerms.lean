import Langlands.Stabilization.Ordinary.Local.InvariantGermRecursion

/-! # Lifting compact lower expansions through the height components -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance] twistedPointTotallyDisconnected
set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The lower expansions on compact tests, with compact changes of chart
and agreement of the two test maps on corresponding height components. -/
def CompactLowerExpansions {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
    (I : InvariantInputs L) (D : GermCentre M)
    (A : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y) : Prop :=
  ∃ (p : ∀ k, (A k).Λ → I.Λ)
    (B : ∀ l k j, (I.levis l).Y.tests.Q →ₗ[ℂ] ((A k).levis j).Y.tests.Q)
    (r : ∀ l k j, HeightImage ((A k).levis j).Y.α → HeightImage (I.levis l).Y.α),
    (∀ k j, Set.range ((A k).levis j).upper.L.chart.j =
      Set.range (I.levis (p k j)).upper.L.chart.j) ∧
    (∀ l k j, p k j = l → ∀ y (f : X.tests.Test) q,
      let O := sourceChart (I.levis l).Y
      let W := sourceChart ((A k).levis j).Y
      O.component (r l k j y) (O.ofCompact q) = O.component (r l k j y) (I.φ l f) →
      W.component y (W.ofCompact (B l k j q)) = W.component y ((A k).φ j f)) ∧
    ∀ l (q : (I.levis l).Y.tests.Q), ∀ᶠ x in D.near (equisingularSupport L),
      ∀ hx : x ∈ sourceGeom M,
        I.lower l ⟨x, hx⟩ ((sourceChart (I.levis l).Y).ofCompact q) =
          ∑ k, ∑ j : (A k).Λ with p k j = l,
            (A k).lower j (u k x) ((sourceChart ((A k).levis j).Y).ofCompact (B l k j q))

/-- Uniform height control on the lower rows and support in the finite
germ spaces for the inputs suffice to use the compact expansions. -/
def CompactLowerGermsStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F) (L : SourceLevi X M)
    (I : InvariantInputs L) (D : GermCentre M)
    (A : ∀ k : I.Λ, InvariantInputs (I.levis k).upper)
    (u : ∀ k : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis k).Y),
    CompactLowerExpansions I D A u →
    (∀ l, ∃ S : Finset (HeightImage (I.levis l).Y.α),
      ∀ᶠ x in D.near (equisingularSupport L), ∀ hx : x ∈ sourceGeom M,
        ∀ q, (∀ y ∈ S, (sourceChart (I.levis l).Y).component y q = 0) →
          I.lower l ⟨x, hx⟩ q = 0) →
    (∀ k, ∃ T : GermCentre (I.levis k).Y,
      ∀ᶠ x in D.near (equisingularSupport L), (u k x).val ∈ T.distributions) →
    LowerGermRecursion I D A u

end Langlands.Stabilization.Ordinary.Local
