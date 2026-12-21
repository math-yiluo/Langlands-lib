import Langlands.Stabilization.Spectral.AdelicUnitTest

/-! # Independence of a finite family of adelic characters after enlargement of places -/

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

universe v w

/-- For every sufficiently large set of places, the restrictions of the twisted
characters of finitely many inequivalent irreducible ordinary test modules to
tests with the omitted unit are linearly independent. -/
def AdelicLevelIndependenceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : AdelicTwist F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
    (∀ p, IsCompact (L p : Set (PlaceGroupPoints F G (.inr p)))) →
    (∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite, atPlace F G (.inr p) x ∈ L p) →
    IsCompact (outside (G := G) L ∅ : Set (AdelicGroupPoints F G)) →
    ∀ (I : Type w) [Finite I] (π : I → AdelicOmegaRep.{0,v} D),
      (∀ i, (π i).IsIrreducible) →
      Pairwise (fun i j => ¬ Nonempty ((π i).core ≃ₗ[D.TestAlgebra] (π j).core)) →
      ∀ᶠ V : Finset (FinitePlace F) in atTop,
        LinearIndependent ℂ (fun i (h : {h : D.Test // IsUnitOff L V h.val}) =>
          (π i).character h.val)

end Langlands.Stabilization.Spectral
