import Langlands.Stabilization.Geometric.Descent.IndexedTransport
import Langlands.Stabilization.Geometric.Descent.SliceLevels

/-! # Measure and raw coefficient data at a bounded semisimple lift -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InvariantSliceData

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {d : RationalFibre q (A.semisimple e)} {K : ∀ i, Levels (G.component i).G}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {p : RationalFibre.BoundedRep K d} {l : H.Index} {E : GlobalDescendant q p.s H l}
    {hc : RationalComponentRatioStatement.{u}} {hb : UnipotentBoundedStatement.{u}}
    {hK : HyperspecialOutside S (K p.i)} {f : RawInvariant χ S}
    {B : InvariantSliceData.{u,v,w,r} hS p E}

/-- Inputs on the descendant at the original levels and on its rational unipotent
representatives. The two raw functions use the corresponding quotient measures. -/
structure MeasuredSlice (B : InvariantSliceData.{u,v,w,r} hS p E) (f : RawInvariant χ S)
    (hc : RationalComponentRatioStatement.{u}) (hb : UnipotentBoundedStatement.{u})
    (hK : HyperspecialOutside S (K p.i)) where
  L : ∀ j, Levels (H.component j).G
  atLift : L l = E.levels (K p.i) p.g
  hyperspecial : ∀ j, HyperspecialOutside S (L j)
  reps : ∀ V : Finset (Place F), Nonempty (H.UnipotentRepresentatives V)
  M : UnipotentIndices.Ratios B.D l hb hS
  a : RawInvariant (E.character χ) S
  projection : a.ThroughQuotient B.C l L
  preserves : ∀ N : NormalizedRows M.lifts (H.indices S l), B.term.PreservesRows N a
  transport : ∀ (N : NormalizedRows M.lifts (H.indices S l)) b, B.term.d.Transportable (N.lift b)
  comparison : B.term.RawComparison K hc hK p.bounded M f a

namespace MeasuredSlice

variable (Y : B.MeasuredSlice f hc hb hK) (hint : ∀ᶠ v in cofinite, G.integralLevels p.i v ≤ K p.i v)
    (ho : UnipotentOutsideStatement.{u}) (hR : RationalUnipotentRatioStatement.{u})
    (hζ : χ.TrivialOnBoundedOutside S) (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hcl : UnipotentClassStatement.{u}) (hi : B.C.EllipticInputs)

set_option maxHeartbeats 600000 in
/-- Construct the complete set of rows over this representative. -/
def sliceRows : InvariantSliceRows.{u,v,w,r} f hS p := by
  let ha := adelicLevels_of_integral (G := G) (i := p.i) hint
  let L := B.descendantLevels hK ha Y.L Y.atLift Y.hyperspecial Y.reps
  let hz := (E.character_trivial_iff χ).mpr hζ
  let N := Y.M.normalize L.hyperspecial_at hR hz
  let W := L.indexedRows hc ho hK p.bounded ha Y.M f Y.a hR hz hu hcl hi Y.projection
    (B.term.rowTransport_of_preservesRows N Y.a hc (Y.preserves N)) (Y.transport N) Y.comparison
  exact ⟨H, l, E, B, W.rows ho ha, W.complete ho ha, W.realized⟩

/-- Forming rows preserves the given term, including its coefficient family and
its choice of Jordan coordinates. -/
theorem sliceRows_term : (Y.sliceRows hint ho hR hζ hu hcl hi).data.term = B.term := rfl

end MeasuredSlice
end Langlands.Stabilization.Geometric.Descent.InvariantSliceData
