import Langlands.Endoscopy.Tempered.StableExponentialStatement
import Langlands.Endoscopy.Tempered.CompactMeasuresStatement
import Langlands.Endoscopy.Tempered.PacketNeighborhoodsStatement

/-! # A stable orbital row in the exponential chart -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis LieKernel LieTrace BaseChange KernelRows ChartRows TraceFormula
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe r i j

/-- For the stable side, representatives of a single geometric orbit on the two
sides of an exponential chart give a measured fiber. Group factors are prescribed
at the base Lie discriminant and only the group orbits need to meet the chart. -/
def StableFiberStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (hp : LieTrace.Converges P), IsConnectedReductive G →
    CompactNormalized P.measures →
    ∀ {Q : Type r} (A : OrbitalRows G Q) (hA : ∀ q a, Regular G (A.point q a)) (q : Q)
    {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
    (c : I) (e : OpenPartialHomeomorph (Space G) (rationalPoints G)),
    (∀ z ∈ e.source, IsLieExponential G z (e z)) →
    ∀ x ∈ e.source, LieOrbitRepresentatives (rationalPoints G) (stable G (SeparableClosure F) x)
      (A.point q) →
    (∀ a, A.weight q a = 1) →
    (∀ h, h ∈ groupClass G (e x) ↔
      ∃ b, ∃ v : rationalPoints G, v⁻¹ * T.rep c b * v = h) →
    (∀ b b' (v : rationalPoints G), v⁻¹ * T.rep c b * v = T.rep c b' → b = b') →
    (∀ b, ∃ v : rationalPoints G, v⁻¹ * T.rep c b * v ∈ e.target) →
    (∀ b, ∃ k : HasLargestCompactOpenSubgroup (twistedCentralizer (MonoidHom.id _) (T.rep c b)),
      T.centralizerMeasure (T.rep c b) = k.haar) →
    (∀ b, T.factor c (T.rep c b) = lieDiscriminantFactor F x) →
    Fiber T e c (rows P hp A hA q)

end Langlands.Endoscopy.Tempered
