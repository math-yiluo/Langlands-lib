import Langlands.Stabilization.Global.FiniteSlices
import Langlands.Stabilization.Global.HeckeLevels
import Langlands.Stabilization.StandardModel.FinitePlaceProduct

/-! # Restricted products of symmetric Hecke tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData

local notation "A" => AdelicGroupPoints F G

variable (D : HeckeData F G) (σ : Symmetries F G)
  (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (S : Finset (FinitePlace F))

/-- Compact subsets have uniformly integral components almost everywhere. -/
def Covers : Prop :=
  ∀ C : Set A, IsCompact C → ∃ V : Finset (FinitePlace F),
    ∀ x ∈ C, ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p

/-- A central translate of the outside unit at `x`, with no shift at the
places in `S` or at infinity. -/
def OutsideShift (x : A) (z : D.X) : Prop :=
  infinite F G z.val = 1 ∧ (∀ p ∈ S, atPlace F G (.inr p) z.val = 1) ∧
    ∀ p ∉ S, atPlace F G (.inr p) (x * z.val⁻¹) ∈ L p

/-- The outside factor, with inverse central character. -/
def outsideValue (x : A) : ℂ :=
  if h : ∃ z, D.OutsideShift L S x z then ((D.χ h.choose)⁻¹ : ℂˣ).val else 0

/-- Keep all infinite coordinates together when taking a slice. -/
def infiniteTests : Submodule ℂ (InfiniteAdelicGroupPoints F G → ℂ) :=
  Submodule.span ℂ {u | ∃ f : D.symmetric σ, ∃ t : FiniteAdelicGroupPoints F G,
    u = fun a => f.val (pair F G a t)}

/-- The product on the specified finite set, one joint infinite test and the
outside unit with central character. -/
def restricted (u : D.infiniteTests σ) (v : ∀ p : FinitePlace F, D.localTests σ (.inr p)) : A → ℂ :=
  fun x => u.val (infinite F G x) *
    (∏ p ∈ S, (v p).val (atPlace F G (.inr p) x)) * D.outsideValue L S x

/-- Only products that are themselves symmetric Hecke tests occur. -/
def products : Set ↥(D.symmetric σ) :=
  {g | ∃ u v, g.val = D.restricted σ L S u v}

end HeckeData

/-- For every symmetric test, at every sufficiently large finite set of
places, there is a finite expansion by products in the very same space. -/
def RestrictedHeckeStatement : Prop :=
  PlaceTestsStatement → FiniteSlicesStatement → StandardModel.FinitePlaceProductStatement →
  HeckeLevelsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
    D.CompatibleLevels L → HeckeData.Covers L →
    (∀ z : D.X, ofInfinite F G (infinite F G z.val) ∈ D.X) →
    (∀ p : FinitePlace F, D.Separated (.inr p)) →
    ∀ f : D.symmetric σ, ∃ V : Finset (FinitePlace F), ∀ S : Finset (FinitePlace F),
      V ⊆ S → f ∈ Submodule.span ℂ (D.products σ L S)

end Langlands.Stabilization.Global
