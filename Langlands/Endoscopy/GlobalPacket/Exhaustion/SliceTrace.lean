import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceFactors
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! # Continuous infinite-place tables on spaces of Hecke tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical BoundedContinuousFunction
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u

/-- Infinite-place integrals against bounded continuous coefficients form a
continuous linear table on each parameter space. The values are prescribed
for every normalized separated presentation of every generator. -/
def SliceTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X)
    {S₀ : Finset (FinitePlace F)} (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    {σ : Symmetries F X.G} (A : SliceFamily X σ S₀) (j : A.J) {I : Type u}
    (φ : I → ∀ i : NumberField.InfinitePlace F, PlaceGroupPoints F X.G (.inl i) →ᵇ ℂ),
    ∃ trace : A.V j →L[ℂ] (I → ℂ), ∀ b ∈ A.W j,
      ∀ u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i),
        SeparatedTest N (slicePlaces (A.S j)) (A.test j b).val
          (sliceFactors X σ (A.S j) u (A.v j)) →
        ∀ k, trace b k = ∏ i, ∫ x, (u i).val x * φ k i x ∂N.localMeasure (.inl i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
