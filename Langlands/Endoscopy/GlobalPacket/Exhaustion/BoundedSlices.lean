import Langlands.Endoscopy.GlobalPacket.Exhaustion.AdelicSlices
import Langlands.Stabilization.Global.InfiniteSlices

/-! # Separation of all infinite coordinates at a common Hecke bound -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

section
variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : Symmetries F G)

/-- Products with prescribed finite factor, one local test per infinite place
and an overall scalar. The entire test must satisfy the given bound. -/
def separatedAt (b : D.Bound) (z : AdelicGroupPoints F G → ℂ) : Set ↥(D.symmetric σ) :=
  {g | D.HasBound b g.val ∧ ∃ (c : ℂ) (u : ∀ v : NumberField.InfinitePlace F,
      D.localTests σ (.inl v)), ∀ p, g.val p =
        (∏ v, (u v).val (atPlace F G (.inl v) p)) * c * z p}

end

/-- A single bound works for all approximants and all choices of the fixed
finite factor. Only the coefficient bound at infinity may increase. -/
def BoundedSlicesStatement : Prop :=
  CompactSlicesStatement → SliceL1Statement → AdelicSlicesStatement →
  PlaceTestsStatement → InfiniteSlicesStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : HeckeData F G) (σ : Symmetries F G), D.X = ⊥ →
    (∀ v, D.Separated (.inl v)) → (∀ v, D.CompactAt v) →
    ∀ b : D.Bound, ∃ d : D.Bound, d.level = b.level ∧
    ∀ z : AdelicGroupPoints F G → ℂ, (∀ v x y, z (splice (.inl v) x y) = z y) →
    ∀ f : D.symmetric σ, D.HasBound b f.val →
    (∃ a : AdelicGroupPoints F G → ℂ,
      (∀ x y, (∀ v, atPlace F G (.inl v) x = atPlace F G (.inl v) y) → a x = a y) ∧
      ∀ p, f.val p = a p * z p) →
    ∀ ε : ℝ, 0 < ε → ∃ g ∈ Submodule.span ℂ (separatedAt D σ d z),
      (∫ p, ‖f.val p - g.val p‖ ∂Measure.haar) < ε

end Langlands.Endoscopy.GlobalPacket.Exhaustion
