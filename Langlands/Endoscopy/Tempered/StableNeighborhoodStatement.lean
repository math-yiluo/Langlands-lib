import Langlands.Endoscopy.Tempered.StableFiberStatement
import Langlands.Endoscopy.Tempered.StableDiscriminantStatement
import Langlands.Endoscopy.Tempered.SmallStableStatement

/-! # Stable orbital rows near the origin -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis LieKernel LieTrace BaseChange KernelRows ChartRows TraceFormula Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe r i j

/-- A neighborhood independent of the representatives and coefficient closure
suffices to identify compactly normalized stable sums in an exponential chart. -/
def StableNeighborhoodStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ e : OpenPartialHomeomorph (Space G) (rationalPoints G), 0 ∈ e.source →
    (∀ z ∈ e.source, IsLieExponential G z (e z)) →
    ∀ᶠ x in 𝓝 (0 : Space G), x ∈ e.source ∧
      ∀ {K : Type} [Field K] [Algebra F K] [IsSepClosure F K]
      {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (hp : LieTrace.Converges P),
      CompactNormalized P.measures →
      ∀ {Q : Type r} (A : OrbitalRows G Q) (hA : ∀ q a, Regular G (A.point q a)) (q : Q),
      LieOrbitRepresentatives (rationalPoints G) (stable G K x) (A.point q) →
      (∀ a, A.weight q a = 1) →
      ∀ {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
      (c : I), (∀ h, h ∈ groupClass G (e x) ↔
        ∃ b, ∃ v : rationalPoints G, v⁻¹ * T.rep c b * v = h) →
      (∀ b b' (v : rationalPoints G), v⁻¹ * T.rep c b * v = T.rep c b' → b = b') →
      (∀ b, ∃ k : HasLargestCompactOpenSubgroup (twistedCentralizer (MonoidHom.id _) (T.rep c b)),
        T.centralizerMeasure (T.rep c b) = k.haar) →
      (∀ b, T.factor c (T.rep c b) =
        twistedDiscriminantFactor F (conjugation G (T.rep c b)).toLinearEquiv) →
      Fiber T e c (rows P hp A hA q)

end Langlands.Endoscopy.Tempered
