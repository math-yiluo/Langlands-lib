import Langlands.Stabilization.Local.TwistedMeasuredDescent
import Langlands.Stabilization.Local.TwistedInvariant
import Langlands.Stabilization.Local.TwistedPatching

/-! # The compact correction to epsilon from measured ordinary and endoscopic rows -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
  {H : PointLaws D S}

/-- Identify the endpoints of the invariant systems and impose the two
proper comparison hypotheses. The compact forms are constructed separately. -/
structure MeasuredPair (C : ComparisonInputs t L) (A : StableCoordinates M)
    (P : PointMeasures D) (O : OrdinaryMaps H) where
  presentation : P.Presentation
  top : X.tests.Q ≃ₗ[ℂ] (G ⊤).tests.Q
  bottom : (sourceChart M).almost.Q ≃ₗ[ℂ] (sourceChart (G ⊥)).almost.Q
  labels : TransferLabels C.E A.param.T
  matching : MatchingLabels C.E A.param.P labels
  locus : Set A.param.T
  regular : ∀ p : L.L.regular, A.coord.index p.val ∈ locus
  family : MeasuredLevi.{w} C.E
  link : MeasuredLink family labels locus G
  diagonal : ∀ f, link.θ ⊤ f = (sourceChart (G ⊤)).ofCompact (top f)
  above : ∀ l, l ≠ ⊥ → ∀ f, link.θ l f = S.compactTheta (O.φ l) ⊤ (top f)
  proper : ∀ I, O.IsInvariant P I → ∀ l, l ≠ ⊤ → ∀ (p : L.L.regular)
    (hp : M.tests.eval p.val ∈ sourceGeom M),
      link.IE l (M.tests.eval p.val) = I l ⟨M.tests.eval p.val, hp⟩
  atBottom : ∀ I, O.IsInvariant P I → ∀ (p : L.L.regular)
    (hp : M.tests.eval p.val ∈ sourceGeom M) a,
      I ⊥ ⟨M.tests.eval p.val, hp⟩ (bottom a) = (sourceChart M).almost.eval p.val a
  atTop : ∀ I, O.IsInvariant P I → ∀ (p : L.L.regular)
    (hp : M.tests.eval p.val ∈ sourceGeom M) f,
      I ⊤ ⟨M.tests.eval p.val, hp⟩ ((sourceChart (G ⊤)).ofCompact (top f)) =
        C.invariant.integral (M.tests.eval p.val) f
  atTopE : ∀ (p : L.L.regular) f,
    link.IE ⊤ (M.tests.eval p.val) ((sourceChart (G ⊤)).ofCompact (top f)) =
      C.E.integral C.stable (M.tests.eval p.val) f

namespace MeasuredPair
variable {C : ComparisonInputs t L} {A : StableCoordinates M}
  {P : PointMeasures D} {O : OrdinaryMaps H} (R : MeasuredPair.{v,w} C A P O)

def difference : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q :=
  R.bottom.symm.toLinearMap.comp
    (((S.compactTheta (O.φ ⊥) ⊤).comp R.top.toLinearMap) - R.link.θ ⊥)

def correction (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M) :
    X.tests.Q →ₗ[ℂ] ℂ :=
  R.link.compact (M.tests.eval p.val) -
    (P.compact S ⊤ ⟨M.tests.eval p.val, hp⟩).comp R.top.toLinearMap

end MeasuredPair

def TwistedMeasuredDefectStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
    {D : PointFamily.{v} U} {S : CompactSystem (fun g => (G g).tests)}
    {H : PointLaws D S} {P : PointMeasures D} {O : OrdinaryMaps H}
    {A : StableCoordinates M} (R : MeasuredPair.{v,w} C A P O),
    (∀ (p : L.L.regular), ∃ hp : M.tests.eval p.val ∈ sourceGeom M, ∀ f,
      regularRow C f p = R.correction p hp f +
        (sourceChart M).almost.eval p.val (R.difference f)) ∧
    (∀ f, ∃ K : Set A.param.T, IsCompact K ∧
      ∀ p : L.L.regular, A.coord.index p.val ∉ K →
        ∀ hp, R.correction p hp f = 0) ∧
    ∀ (B : StableCoordinates X) (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ dim : TwistedDimensionStatement.{0}, Expansions dim C I J A B) →
    Epsilon.Realizes (chart M) X.tests A.coord.index B.coord.index (exceptional t B.param.P.value)
      L.L.regular C.invariant.integral (C.E.integral C.stable) A.coord.param
      R.difference (epsilon C B.coord) ∧
    (∃ c : tests t B.param.P.value →ₗ[ℂ] M.tests.Q,
      ∀ f, epsilon C B.coord f = R.difference f.val + (sourceChart M).ofCompact (c f) ∧
        ∀ p hp, M.tests.eval p.val (c f) = R.correction p hp f.val) ∧
    ∀ δ ∈ sourceGeom M,
      Function.HasFiniteSupport (fun a => δ.comp ((sourceChart M).component a)) ∧
      ∀ f : tests t B.param.P.value,
        (∑ᶠ a, δ.comp ((sourceChart M).component a)) (epsilon C B.coord f) =
          C.E.integral C.stable δ f.val - C.invariant.integral δ f.val

end Langlands.Stabilization.Local.Twisted
