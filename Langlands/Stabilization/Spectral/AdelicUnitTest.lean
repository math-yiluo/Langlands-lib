import Langlands.Stabilization.Spectral.AdelicCharacter
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

/-! # Tests with the unit outside a finite set of places -/

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

/-- In the group coordinate the omitted factors are the characteristic functions
of the specified compact opens. The displayed factor is allowed to depend
jointly on all the displayed components. -/
def IsUnitOff {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (FinitePlace F)) (h : AdelicGroupPoints F G → ℂ) : Prop :=
  ∃ f : InfiniteAdelicGroupPoints F G → (∀ p : V, PlaceGroupPoints F G (.inr p.val)) → ℂ,
    h = {x : AdelicGroupPoints F G | ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p}.indicator
      (fun x => f (infinite F G x) (fun p => atPlace F G (.inr p.val) x))

/-- Exhaustion by tests with omitted units, and simultaneous detection of
any finite-dimensional space of functions on the test space. -/
def AdelicUnitTestStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : AdelicTwist F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
    (∀ p, IsCompact (L p : Set (PlaceGroupPoints F G (.inr p)))) →
    (∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite, atPlace F G (.inr p) x ∈ L p) →
    IsCompact (outside (G := G) L ∅ : Set (AdelicGroupPoints F G)) →
    (∀ h : D.Test, ∀ᶠ V : Finset (FinitePlace F) in atTop, IsUnitOff L V h.val) ∧
    (∀ (E : Submodule ℂ (D.Test → ℂ)) [FiniteDimensional ℂ E],
      ∀ᶠ V : Finset (FinitePlace F) in atTop, ∀ f ∈ E,
        (∀ h : D.Test, IsUnitOff L V h.val → f h = 0) → f = 0)

end Langlands.Stabilization.Spectral
