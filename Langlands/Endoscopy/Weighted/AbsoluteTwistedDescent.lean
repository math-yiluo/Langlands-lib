import Langlands.Endoscopy.Weighted.PinnedContributingTransfer
import Langlands.Endoscopy.Weighted.PinnedJordanChart
import Langlands.Endoscopy.Weighted.PinnedShiftInertia
import Langlands.Endoscopy.Weighted.PinnedDiagramRoots

/-! # Absolute transfer on the twisted descent row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w' a b d s
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open PinnedLevi Nonstandard GeometricLie StableOrbit LocalDuality LieOrbitFactor RootCharacter
open scoped GeometricLie
open DiagramReferenceCoordinates DiagramUnramifiedAlignment MatchingFibresCount
attribute [local instance] affineSource affineTarget affineEndo affineFixed

/-- Absolute comparison for a row of regular diagrams with the torus, Levi and
pinning data of the surviving classes. The two final clauses give integral
calibration and the inertia character transformation, respectively. -/
def AbsoluteTwistedDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Q : InducedRegular.{a,b,d,0,w',0} F}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
    {n : ℕ} {J : Type s} [Fintype J] {q : Q.L.rows.regular}
    (I : PinnedLevi T E) (K : PinnedField T) {C : Correction K} (Z : GeometricTarget I C)
    (hp : D.HasPinning) (_row : Z.Row q) (S : SurvivingClasses Q q (fun _ : Fin n => J))
    (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
    (A : ∀ y, ExponentialPosition I K S y) (R : ∀ y, (A y).FullTransfer),
    let γ₀ := Q.L.q q.val
    let Δ := C.O.diagramLocus (Z.point γ₀)
    (∀ (δ : Δ), Z.Contributes hp δ →
      ∃ (y : Fin n) (x : J) (a : Q.M), Q.L.P.conj a (Z.leviPoint q hp δ) = S.source ⟨y,x⟩) ∧
    (∀ (y : Fin n) (x : J),
      ∃ δ : Δ, Z.leviPoint q hp δ = S.source ⟨y,x⟩ ∧
        Z.absoluteFactor q hp δ = ((R y).read.product x : ℂ) ∧
        Z.absoluteFactor q hp δ = ((R y).read.correctedProduct x : ℂ) *
          typeThreeCorrection ((R y).chart.matchedRoots (R y).roots).q.factor ∧
        ∀ c : (A y).shifted.R.orbit x,
          Z.absoluteFactor q hp δ * (W.ω ((A y).shifted.R.transporter x c) : ℂ) =
            ((R y).multiplier : ℂ) *
              (R y).chart.target.orbit.rationalFactor ((A y).shifted.point ⟨x,c⟩)) ∧
    (∀ (y : Fin n) (x : J) (c : (A y).shifted.R.orbit x),
      let L := (A y).shifted
      let t := scOrbitTransporter L.R.π (L.R.X x) c
      L.point ⟨x,c⟩ = L.read (t⁻¹ • L.R.pr (L.R.X x)) ∧
      ((R y).presentation W hn).X₀.point ⟨x,c⟩ = (A y).action.embed (L.point ⟨x,c⟩) ∧
      ∀ (δ : Δ) (a : Q.M), Q.L.P.conj a (Z.leviPoint q hp δ) = S.source ⟨y,x⟩ →
        Z.absoluteFactor q hp δ * (W.ω (a.val * L.R.incl t) : ℂ) =
          ((R y).multiplier : ℂ) * (R y).chart.target.orbit.rationalFactor (L.point ⟨x,c⟩)) ∧
    (∀ (N : Z.HyperspecialLifts hp) (δ : Δ) (k : Q.L.Diagram),
      Q.L.U.diagram k γ₀ (Z.leviPoint q hp δ) →
      Z.absoluteFactor q hp δ =
        (Q.L.U.adjointFactor k (Q.L.P.ad (Z.leviPoint q hp δ)) : ℂ) *
        (((Z.frames hp).model.sourceExtension N.level).value (Z.leviPoint q hp δ) : ℂ) /
        (N.chart.extension.value γ₀ : ℂ)) ∧
    (D.HasRootNorms → Z.HyperspecialLifts hp →
      ∀ (jordan : DiagramJordan D (Z.point γ₀)) (pos : Z.PositionedDiagram q jordan),
      Z.BarredRoots q pos.base → ∀ (y : Fin n) (N : (R y).ArithmeticReduction), N.Calibrated →
        (R y).multiplier = 1 ∧ ∀ (x : J) (c : (A y).shifted.R.orbit x),
          let r := (R y).chart.matchedRoots (R y).roots
          let h := ((R y).read.correctedProduct x : ℂ) *
            (W.ω ((A y).shifted.R.transporter x c) : ℂ) = (R y).factor ⟨x,c⟩
          (h ↔ typeThreeCorrection r.q.factor = 1) ∧ (r.UnramifiedDoubled → h)) ∧
    (∀ (p : DiagramOriginalPosition T) (s₀ : (p.original I.action).datum.Y →+ Additive ℂˣ),
      (p.original I.action).ReferenceEndoscopy s₀ → ∀ (jordan : DiagramJordan D (Z.point γ₀)),
      (∀ y, Z.JordanChart q p s₀ jordan (R y)) →
      (∀ y, ¬ (A y).shift.m.UnramifiedTorus) →
      (Q.sums q).transferred = 0 ∧ ∀ y : Fin n,
        let χ := (R y).chart.multiplier (A y).V₁ (R y).integral
        χ ≠ 1 ∧ ∀ z : (A y).N.integralPoints (A y).H₁,
          ∃ e : Equiv.Perm (A y).shifted.Index, ∀ c,
            z.val • (A y).V₁.differential ((A y).shifted.point c) ∈
              orbit (A y).V₁.rationalImage ((A y).V₁.differential ((A y).shifted.point (e c))) ∧
            (R y).factor (e c) = (χ z : ℂ) * (R y).factor c ∧
            ∀ (δ δ' : Δ) (a a' : Q.M),
              Q.L.P.conj a (Z.leviPoint q hp δ) = S.source ⟨y,c.1⟩ →
              Q.L.P.conj a' (Z.leviPoint q hp δ') = S.source ⟨y,(e c).1⟩ →
              Z.weighted hp S W (A y) δ' a' (e c) = (χ z : ℂ) * Z.weighted hp S W (A y) δ a c)

end Unramified
end Langlands.Endoscopy.Weighted
