import Langlands.Endoscopy.Weighted.CommonLeviProjection
import Langlands.Endoscopy.Weighted.CommonSourceCharacter
import Langlands.Endoscopy.Weighted.CommonPinnedFactors

/-! # Comparison on the common shifted classes using the preimage Levi -/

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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

/-- Comparison inputs at one twist. The full group supplies the weight, while the
    source character has a parameter on the original Levi. -/
structure LeviData where
  V : J.FullTorus C₁ i
  agree : V.Agrees
  placement : J.toShift.shifted.TorusPlacement (J.schemeInclusion i)
  source : J.SourceParameter i placement
  projection : V.Projection
  split : J.InitialSplit i
  o : P.L.X
  o' : P.L.X'
  ho : P.L.U.source.lift o = 1
  ho' : P.L.U.target.lift o' = 1
  pin : let E := V.pinning r₀
        let R₀ := C₁.matchedRoots r₀
        ClassDescent.ReadsPinned (P := P) (j := j) E.orbit E.t E.i E.Q E.Z E.ct R₀.q.factor
          (R₀.R.value (R₀.m.ε * R₀.m.g)) (R₀.q.regular R₀.m.regular) projection.point

namespace LeviData
variable {J C₁ r₀ i} (D₁ : J.LeviData C₁ r₀ i)

/-- Ratio of the two factors at the initial point. -/
def κ : ℂˣ := (D₁.V.pinning r₀).multiplier (P.L.U.target.extension D₁.o')
  (P.L.U.source.extension D₁.o) (P.L.q j.val)
  (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val)

/-- The geometric transporter from the initial point supplies the pinning used for
    the actual class. The refinement then uses the inverse of the integral transporter. -/
theorem compare_source (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    D₀.family.classes.sourceFactor ⟨i,x⟩ *
      (P.L.ω (MatchedExpansion.leviTransporter (P := P) (J := fun _ : D₀.Twists => D₀.Classes)
        (y := i) (A := J.refinement i) (h := J.levi i) x a) : ℂ) =
    (D₁.κ : ℂ) * J.lieFactor C₁ ⟨x,a⟩ := by
  let E := D₁.V.pinning r₀
  let R₀ := C₁.matchedRoots r₀
  obtain ⟨k, hk⟩ := D₀.family.classes.diagram_source ⟨i,x⟩
  obtain ⟨g, hg, hpg⟩ := D₁.projection.pinning_point r₀ D₁.split x
  have hx : D₀.family.classes.sourceFactor ⟨i,x⟩ =
      (mwAbsoluteAt E.Q (E.i.pinAt E.ct g) E.Z R₀.q.factor (R₀.R.value (R₀.m.ε * R₀.m.g))
        (R₀.q.regular R₀.m.regular) (P.L.U.target.extension D₁.o') (P.L.U.source.extension D₁.o)
        (P.L.q j.val) (D₀.family.classes.source ⟨i,x⟩) : ℂ) := by
    rw [D₀.family.classes.sourceFactor_eq _ k hk, D₁.pin k _ hk g hpg,
      P.L.U.source.lift_eq D₁.ho, P.L.U.target.lift_eq D₁.ho', mwAbsoluteAt, mwAbsolute]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    ring
  have hc := E.i.compare_refinement (R := (J.refinement i).R) (Y₀ := (J.refinement i).W)
    E.Q E.Z R₀.q.factor (R₀.R.value (R₀.m.ε * R₀.m.g))
    (R₀.q.regular R₀.m.regular) (P.L.U.target.extension D₁.o') (P.L.U.source.extension D₁.o)
    (D₁.V.restriction r₀) (P.L.q j.val)
    (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val)
    J.toShift.shifted.decomposition.lifts (J.toShift.shifted.abelianLift C₁.target.orbit).center
    (fun v => (extend Ω D₀.upper.group v).val)
    (J.projection.extend_act J.toShift.shifted.decomposition)
    (J.refinement i).π (J.refinement i).pr (J.refinement i).X ⟨x,a⟩ g hg (E.i.pinAt_transport E.ct g)
    _ (D₁.source.multiplier C₁ D₁.split x)
  rw [← P.L.P.mul_left, inv_mul_cancel_right, source_eq, ← hx] at hc
  have hω := DFunLike.congr_fun (D₁.V.weight D₁.agree)
    (scOrbitTransporter (J.refinement i).π ((J.refinement i).X x) a)
  exact (congrArg (fun z : ℂˣ => D₀.family.classes.sourceFactor ⟨i,x⟩ * (z : ℂ)) hω.symm).trans hc

/-- The relative constant and the two lift values are the only contributions to the scalar. -/
theorem scalar : (D₁.κ : ℂ) = (D₁.V.pinning r₀).relative *
    (((P.L.U.target.lift (P.L.q j.val))⁻¹ *
      P.L.U.source.lift (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val)
        (D₀.torsionPoint i).val) : ℂˣ) : ℂ) := by
  rw [κ, P.L.U.source.lift_eq D₁.ho, P.L.U.target.lift_eq D₁.ho']
  exact (D₁.V.pinning r₀).multiplier_eq _ _ _ _ (D₁.V.restriction r₀)

end LeviData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
