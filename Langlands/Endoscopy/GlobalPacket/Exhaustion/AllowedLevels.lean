import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeEquivalence
import Langlands.Stabilization.Global.RestrictedHecke

/-! # Eventual admissibility of symmetric Hecke tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- Every symmetric test is an allowed linear combination of restricted tensors
at every sufficiently large level, for any smooth presentation of the group. -/
def AllowedLevelsStatement : Prop :=
  PlaceTestsStatement → FiniteSlicesStatement → StandardModel.FinitePlaceProductStatement →
  HeckeLevelsStatement → RestrictedHeckeStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X)
    (σ : HeckeData.Symmetries F X.G), HeckeData.Covers X.U.K →
    ∀ f : X.D.symmetric σ, ∃ V : Finset (FinitePlace F), ∀ S : Finset (FinitePlace F),
      V ⊆ S → ∀ {d : ℕ} (hs : SmoothOfRelativeDimension d X.G.X.hom),
        AllowedTest hs X.D σ X.U.K S f.val

end Langlands.Endoscopy.GlobalPacket.Exhaustion
