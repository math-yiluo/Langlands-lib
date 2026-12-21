import Langlands.Stabilization.Spectral.AdelicUnitTest
import Langlands.Stabilization.Global.Hecke

/-! # Ordinary Hecke tests and the compact-finite test space -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

/-- With ordinary translation and the same compact at infinity, the Hecke
bound implies bi-finiteness. For trivial central subgroup the test spaces
coincide, also at level on functions with the omitted unit. -/
def AdelicHeckeTestStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (D : AdelicTwist F G)
    (H : Langlands.Stabilization.Global.HeckeData F G),
    (∀ x, H.θ x = x) → H.K = D.K → ∀ f : AdelicGroupPoints F G → ℂ,
    (f ∈ H.space → HasCompactSupport f → ∃ h : D.Test, h.val = f) ∧
    (H.X = ⊥ → (f ∈ H.space ↔ ∃ h : D.Test, h.val = f) ∧
      ∀ (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
        (V : Finset (FinitePlace F)), IsUnitOff L V f →
        (f ∈ H.atLevel L V ↔ ∃ h : D.Test, h.val = f))

end Langlands.Stabilization.Spectral
