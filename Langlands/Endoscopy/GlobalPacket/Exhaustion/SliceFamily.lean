import Langlands.Endoscopy.GlobalPacket.Exhaustion.LevelSlices

/-! # Seminormed test families at cofinal Hecke levels -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- Test families for comparison. Each parameter space has a common bound and
outside level, and its nonzero separated generators have a fixed finite weight. -/
structure SliceFamily {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [LocallyOfFiniteType X.G.X.hom] (σ : Symmetries F X.G) (V₀ : Finset (FinitePlace F)) where
  J : Type
  [nonempty : Nonempty J]
  V : J → Type
  [add : ∀ j, SeminormedAddCommGroup (V j)]
  [normed : ∀ j, NormedSpace ℂ (V j)]
  S : J → Finset (FinitePlace F)
  admissible : ∀ j, X.V ⊆ S j
  large : ∀ j, V₀ ⊆ S j
  d : J → X.D.Bound
  v : J → ∀ p : FinitePlace F, X.D.localTests σ (.inr p)
  test : ∀ j, V j →ₗ[ℂ] X.D.symmetric σ
  level : ∀ j, V j →ₗ[ℂ] X.Level (S j)
  W : ∀ j, Set (V j)
  same : ∀ j b, (level j b).val = (test j b).val
  bound : ∀ j b, X.D.HasBound (d j) (test j b).val
  norm : ∀ j b, (∫ x, ‖(test j b).val x‖ ∂Measure.haar) = ‖b‖
  separated : ∀ j, ∀ b ∈ W j, test j b ≠ 0 ∧
    test j b ∈ separatedAt X.D σ (d j) (finiteWeight X σ (S j) (v j))
  dense : ∀ j, Dense (Submodule.span ℂ (W j) : Set (V j))
  span : Submodule.span ℂ {f | ∃ j b, test j b = f} = ⊤

attribute [instance] SliceFamily.nonempty SliceFamily.add SliceFamily.normed

/-- Simultaneous construction of seminormed test families above any initial level. -/
def SliceFamilyStatement : Prop :=
  CompactSlicesStatement → SliceL1Statement → AdelicSlicesStatement →
  PlaceTestsStatement → InfiniteSlicesStatement → BoundedSlicesStatement → LevelSlicesStatement →
  FiniteSlicesStatement → StandardModel.FinitePlaceProductStatement → HeckeLevelsStatement →
  RestrictedHeckeStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X)
    (σ : Symmetries F X.G), (∀ i, X.D.CompactAt i) → HeckeData.Covers X.U.K →
    ∀ V₀ : Finset (FinitePlace F), Nonempty (SliceFamily X σ V₀)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
