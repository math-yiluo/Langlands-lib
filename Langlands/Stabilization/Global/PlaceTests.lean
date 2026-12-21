import Langlands.Stabilization.Global.Hecke
import Langlands.Global.AdelicFiniteSetSplit

/-! # The test at one place and the test away from it -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData

variable (D : HeckeData F G) (σ : Symmetries F G) (v : Place F)

local notation "A" => AdelicGroupPoints F G
local notation "V" => PlaceGroupPoints F G v

/-- Remove the component at `v` from an adelic point. -/
def awayPart (x : A) : (awayKernel F G {v}) :=
  ⟨(ofPlace F G v (atPlace F G v x))⁻¹ * x, by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    rw [map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]⟩

/-- The pointwise product in the one-place decomposition, on unrestricted functions. -/
def multiplyAt (f : V → ℂ) (g : (awayKernel F G {v}) → ℂ) : A → ℂ :=
  fun x => f (atPlace F G v x) * g (awayPart v x)

/-- Span of slices with the complementary coordinates fixed. -/
def localTests : Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ {p | ∃ f : D.symmetric σ, ∃ y : (awayKernel F G {v}),
    p = fun x => f.val (ofPlace F G v x * y.val)}

/-- Span of slices with the `v` coordinate fixed. -/
def awayTests : Submodule ℂ ((awayKernel F G {v}) → ℂ) :=
  Submodule.span ℂ {p | ∃ f : D.symmetric σ, ∃ x : V,
    p = fun y => f.val (ofPlace F G v x * y.val)}

/-- Closure under forming products, a property of the adelic Hecke datum. -/
def Splits : Prop :=
  ∀ f ∈ D.localTests σ v, ∀ g ∈ D.awayTests σ v, multiplyAt v f g ∈ D.symmetric σ

def prodAt (h : D.Splits σ v) (f : D.localTests σ v) (g : D.awayTests σ v) : D.symmetric σ :=
  ⟨multiplyAt v f.val g.val, h _ f.property _ g.property⟩

end HeckeData

open HeckeData

/-- It suffices to check closure on two slices. Both factors of any nonzero
pure test belong to the corresponding slice spaces, even without closure. -/
def PlaceTestsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : Symmetries F G) (v : Place F),
    (D.Splits σ v ↔ ∀ (p q : D.symmetric σ) (x : PlaceGroupPoints F G v)
        (y : awayKernel F G {v}),
      multiplyAt v (fun a => p.val (ofPlace F G v a * y.val))
        (fun b => q.val (ofPlace F G v x * b.val)) ∈ D.symmetric σ) ∧
    (∀ (f : PlaceGroupPoints F G v → ℂ) (g : awayKernel F G {v} → ℂ),
      multiplyAt v f g ∈ D.symmetric σ →
      (g ≠ 0 → f ∈ D.localTests σ v) ∧ (f ≠ 0 → g ∈ D.awayTests σ v)) ∧
    (∀ (h : D.Splits σ v) (f : D.localTests σ v) (g : D.awayTests σ v)
        (x : PlaceGroupPoints F G v) (y : awayKernel F G {v}),
      (D.prodAt σ v h f g).val (ofPlace F G v x * y.val) = f.val x * g.val y)

end Langlands.Stabilization.Global
