import Langlands.Endoscopy.CoTempered.PointIntegralBridge

/-! # Common compact denominators for both reflection operators -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MaximalReflection Plancherel Plancherel.StandardIntertwining Aubert.General

universe g r u v₀

/-- An entire numerator after clearing by one nontrivial entire scalar.
There is no prescription at the zeros of the denominator. -/
def EntireQuotient (m : ℂ → ℂ) : Prop :=
  ∃ d b : ℂ → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ s, d s ≠ 0) ∧
    AnalyticOnNhd ℂ b Set.univ ∧ ∀ s, d s ≠ 0 → d s * m s = b s

/-- Haar data for the original group. The two quotients here use the
source radical and its conjugate by the identity, respectively. -/
def ReflectionMeasure {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
    [NonarchimedeanGroup X] (D : Parabolic X) (w : Lift D D)
    [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
    (vol : Measure (WeylQuotient D.N w.pullback.N 1)) : Prop :=
  IsUnimodularModulus D.N D.closed ∧
  IsUnimodularModulus w.pullback.N w.pullback.closed ∧
  ∃ (_ : MeasurableSpace w.pullback.N) (_ : BorelSpace w.pullback.N)
    (_ : MeasurableSpace (D.N.subgroupOf w.pullback.N)) (_ : BorelSpace (D.N.subgroupOf w.pullback.N))
    (_ : MeasurableSpace (QuotientSpace (U := D.N) w.pullback.N))
    (_ : BorelSpace (QuotientSpace (U := D.N) w.pullback.N))
    (q : Measure (QuotientSpace (U := D.N) w.pullback.N))
    (μU : Measure w.pullback.N) (μI : Measure (D.N.subgroupOf w.pullback.N))
    (_ : IsHaarMeasure μU) (_ : μU.Regular) (_ : IsMulRightInvariant μU)
    (_ : IsHaarMeasure μI) (_ : μI.Regular) (_ : IsMulRightInvariant μI),
    SquaredModulusCompatibility D.split D.closed w.pullback.split w.pullback.closed ∧
    QuotientIntegration.IsCompatible (D.N.subgroupOf w.pullback.N) μU μI q ∧
    ∃ e : QuotientSpace (U := D.N) w.pullback.N → WeylQuotient D.N w.pullback.N 1,
      MeasurePreserving e q vol ∧ ∀ y : w.pullback.N, e (Quotient.mk _ y) = Quotient.mk _ y

set_option maxHeartbeats 2500000 in
/-- The two continuations on the line with the specified normalizations on
each open subset of a common right half-plane. -/
def ReflectedDenominatorsStatement : Prop :=
  ∀ {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
    [NonarchimedeanGroup X] [T2Space X] {K : OpenSubgroup X} (A : Series.{g,r,0} ℂ K)
    (ls ε : X) (hw : ∀ g : X, g ∈ A.D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ A.D.M),
    let w := titsLift A.D ls ε hw
    ∀ [MeasurableSpace w.domain] [BorelSpace w.domain]
      [MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)]
      [BorelSpace (WeylQuotient A.D.N w.pullback.N 1)]
      (ρ : Measure w.domain) (ν : Measure (WeylQuotient A.D.N w.pullback.N 1))
      (a : A.D.M → ℝ) (m mA κ : ℂ → ℂ),
      IsClosed (A.D.M : Set X) → MeasurePreserving w.transports_pullback.quotient ν ρ →
      IsLine A.family a → PointPresentation.{g,r,u,v₀} A w ν → ReflectionMeasure A.D w ν →
      EntireQuotient m → EntireQuotient mA → EntireQuotient κ →
      ∃ (C : ℝ) (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate w).induced s).act)
        (B : ∀ s, SameLeviFamily A.D.M (A.family s)),
      let N := fun s => w.normalizedOperator (A.family s) (B s) (κ s)
      A.ClearedValues (A.translate w) R ∧ A.ClearedValues (A.translate w) N ∧
      (∀ U : Set ℂ, IsOpen U → U.Nonempty → U ⊆ {s | C < s.re} →
        (∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))),
          w.Realizes (A.family s) ρ J ∧ ∀ f, R s f = m s • J f) ∧
        (∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap
            (w.pullback.toParabolic.ind (A.family s)),
          A.D.toLevi.Realizes w.pullback (A.family s) ν J ∧
            ∀ f, B s A.D.toLevi w.pullback f = mA s • J f)) ∧
      (∀ f, Flat A.D K.toSubgroup A.family f → ∀ x ω, MeromorphicOn (coeff R f x ω) Set.univ) ∧
      (∀ f, Flat A.D K.toSubgroup A.family f → ∀ x ω, MeromorphicOn (coeff N f x ω) Set.univ) ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ f, Flat A.D K.toSubgroup A.family f → ∀ x ω,
        AnalyticAt ℂ (coeff R f x ω) s ∧ AnalyticAt ℂ (coeff N f x ω) s

end Langlands.Endoscopy.CoTempered.MainDiagram
