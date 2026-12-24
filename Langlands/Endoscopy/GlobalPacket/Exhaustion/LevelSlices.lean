import Langlands.Endoscopy.GlobalPacket.Exhaustion.BoundedSlices
import Langlands.Stabilization.Global.RestrictedHecke
import Langlands.Stabilization.Global.HeckeDiscrete

/-! # Separated approximants at the original outside level -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- Fixed finite local tests, with the ordinary outside unit. -/
def finiteWeight {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    (σ : Symmetries F X.G) (S : Finset (FinitePlace F))
    (v : ∀ p : FinitePlace F, X.D.localTests σ (.inr p)) (x : AdelicGroupPoints F X.G) : ℂ :=
  (∏ p ∈ S, (v p).val (atPlace F X.G (.inr p) x)) *
    if ∀ p ∉ S, atPlace F X.G (.inr p) x ∈ X.U.K p then 1 else 0

/-- A product with joint infinite part and its separated approximants lie at
one level and may be taken with one common Hecke bound. -/
def LevelSlicesStatement : Prop :=
  CompactSlicesStatement → SliceL1Statement → AdelicSlicesStatement →
  PlaceTestsStatement → InfiniteSlicesStatement → BoundedSlicesStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X)
    (σ : Symmetries F X.G), (∀ i, X.D.CompactAt i) →
    ∀ (S : Finset (FinitePlace F)) (v : ∀ p : FinitePlace F, X.D.localTests σ (.inr p)),
      let W := fun d => separatedAt X.D σ d (finiteWeight X σ S v)
      (∀ d, ∀ g ∈ W d, g.val ∈ X.Level S) ∧
      ∀ f : X.D.symmetric σ, (∃ u, f.val = X.D.restricted σ X.U.K S u v) →
        f.val ∈ X.Level S ∧ ∃ d : X.D.Bound, X.D.HasBound d f.val ∧
          ∀ ε : ℝ, 0 < ε → ∃ g ∈ Submodule.span ℂ (W d),
            (∫ p, ‖f.val p - g.val p‖ ∂Measure.haar) < ε

end Langlands.Endoscopy.GlobalPacket.Exhaustion
