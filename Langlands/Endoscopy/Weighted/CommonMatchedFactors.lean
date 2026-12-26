import Langlands.Endoscopy.Weighted.CommonShiftedCentralizer
import Langlands.Endoscopy.Weighted.CommonPinnedFactors

/-! # Factor comparison from geometric data at the twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof

open CoveringLevi SimultaneousTransfer

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (r₀ : C₁.RootConditions) (i : D₀.Twists)

/-- Geometric inputs at one surviving twist. The only group factor evaluation
    is the pinned formula, with the root product of the common chart. -/
structure MatchedData where
  V : J.TorusData C₁ i
  parameters : V.Parameters
  projection : V.Projection
  split : J.InitialSplit i
  o : P.L.X
  o' : P.L.X'
  ho : P.L.U.source.lift o = 1
  ho' : P.L.U.target.lift o' = 1
  pin : let E := V.matchData.pinning r₀
        let R₀ := C₁.matchedRoots r₀
        ClassDescent.ReadsPinned (P := P) (j := j) E.orbit E.t E.i E.Q E.Z E.ct R₀.q.factor
          (R₀.R.value (R₀.m.ε * R₀.m.g)) (R₀.q.regular R₀.m.regular) projection.point

namespace MatchedData
variable {J C₁ r₀ i} (D₁ : J.MatchedData C₁ r₀ i)

/-- Realize the matched expansion on exactly the classes used by the integral. -/
def matched : CoveringLevi.MatchedExpansion D₀.family.classes i (J.refinement i) (J.levi i) where
  R := C₁.matchedRoots r₀
  E := D₁.V.matchData.pinning r₀
  Uₐ := GeometricLie.Points (SeparableClosure F) (D₁.V.placement.choice D₁.V.sc).scTorus.toGrp
  Vₐ := GeometricLie.Points (SeparableClosure F) D₁.V.placement.T.toGrp
  Gbar := GeometricLie.Points (SeparableClosure F) D.G
  Kₐ := ambientComplex (SeparableClosure F) (D₁.V.placement.choice D₁.V.sc)
  πₐ := TorusAbelianization.projection (SeparableClosure F) (D₁.V.placement.choice D₁.V.sc)
  Ab := D₁.V.subgroupAb
  l := J.toShift.shifted.decomposition.lifts
  Vᵣ := J.toShift.shifted.lower C₁.target.orbit
  Rbar := GeometricLie.Points (SeparableClosure F) D₀.lower.group
  ar := GaloisPoint.coefficientAction F (SeparableClosure F) D₀.lower.group
  Kᵣ := J.toShift.shifted.stabilizerComplex C₁.target.orbit
  N := J.toShift.shifted.abelianLift C₁.target.orbit
  Bₐ := Dual (Lattice F (SeparableClosure F) D₁.V.placement.T)
  Nₐ := Dual (Lattice F (SeparableClosure F) (D₁.V.placement.choice D₁.V.sc).scTorus)
  Bᵣ := Dual (Lattice F (SeparableClosure F) D₁.V.placement.S)
  Nᵣ := Dual (Lattice F (SeparableClosure F) T₀)
  Dₐ := (lattices D₁.V.matchData.π (D₁.V.placement.choice D₁.V.sc).scToTorus).dual continuousDual
  Dᵣ := (lattices D₁.V.matchData.π (D₁.V.placement.differential D₁.V.matchData.a.A)).dual continuousDual
  Pₐ := D₁.V.ambientForm
  Q := D₁.V.stabilizerForm
  characters := D₁.parameters.characters r₀
  o := D₁.o
  o' := D₁.o'
  ho := D₁.ho
  ho' := D₁.ho'
  regular := IsLocallyConstant.const 1
  z₀ := D₁.parameters.z
  param := D₁.parameters.source_parameter
  f v := (extend (SeparableClosure F) D₀.upper.group v).val
  action := J.projection.extend_act J.toShift.shifted.decomposition
  η₀ := (D₀.torsionPoint i).val
  e := B₀.levi.equiv ∘ D₀.unipotent i
  e₀ := B₀.levi.equiv (J.initialPoint i).val
  lift := D₀.lift_unipotent i
  m := (D₁.V.expansion r₀ D₁.split).alongEquiv B₀.levi.equiv
  ad := D₁.projection.ad
  proj := D₁.projection.proj
  p := D₁.projection.point
  left := D₁.projection.equivariant
  central := D₁.projection.central r₀ D₁.split
  base := D₁.projection.initial
  pin := D₁.pin

/-- The common root chart and splitting give exactly the same Lie base value. -/
theorem orbit_base : D₁.matched.E.orbit.base = C₁.target.orbit.base := rfl

/-- Only the group multiplier at the initial rational point remains. -/
theorem scalar : D₁.matched.scalar C₁.target =
    D₁.matched.E.multiplier (P.L.U.target.extension D₁.o') (P.L.U.source.extension D₁.o)
      (P.L.q j.val) (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val) := by
  rw [CoveringLevi.MatchedExpansion.scalar, D₁.orbit_base, mul_div_cancel_right]
  rfl

end MatchedData

/-- Simultaneous comparison against one Lie orbit factor. -/
def matchedFactors (d₁ : ∀ i, J.MatchedData C₁ r₀ i) : J.Factors C₁ where
  matched i := (d₁ i).matched
  transport i := (d₁ i).V.matchData.transport r₀
  character i := (d₁ i).V.matchData.characterTransport r₀
  compatible _ _ := rfl

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
