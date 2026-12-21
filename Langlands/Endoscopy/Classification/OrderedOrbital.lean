import Langlands.Endoscopy.Classification.OrderedLevi
import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.Transfer.Matching
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Rational coordinates for the ordered orbital equations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
open MeasureTheory HarmonicAnalysis SimultaneousTransfer QuotientIntegration
open scoped PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace LocalGroup.conjugation
universe g b

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
    {L A B : LocalGroup.{g}} (O : OrderedOrbits L A B) (m : LocalMatching X Y)

/-- Class lists on the packet side and in the rational charts. The same
nonzero scalar may be applied to the two sides of a raw equation. -/
structure Classes where
  row : m.N.rows Y.E → O.Regular
  covers : Function.Surjective row
  scale : m.N.rows Y.E → ℂˣ
  source : ∀ δ, Fin (O.source (row δ)).count ≃ ↥(m.reps δ).reps
  target : ∀ δ, Fin (O.pos (row δ)).count × Fin (O.neg (row δ)).count ≃
    ↥(Y.S.representatives δ.val).reps

variable {O m}
namespace Classes
variable (C : O.Classes m)

/-- Identify the source integrands on the quotients by the full stabilizers.
The transfer factor is in the raw convention of `Transfer.Matches`. -/
def SourceTest (f : SchwartzBruhat L.X) (u : SchwartzBruhat (GroupScheme.rationalPoints X.G)) : Prop :=
  ∀ δ j,
    let a := (O.source (C.row δ)).term j
    let p := (C.source δ j).val
    letI := a.space
    ∃ e : LeftQuotient (MulAction.stabilizer L.identity.toSubgroup a.x) ≃ᵐ
        LeftQuotient ((rationalTwist X.α).centralizer p.val),
      MeasurePreserving e a.ν (X.D.full p).ν ∧
      ∀ q, a.weight * ActionOrbital.orbitFunction L.identity.toSubgroup a.x f q =
        (C.scale δ : ℂ) * Transfer.rawFactor m.A δ.val p *
          weightedOrbit (rationalTwist X.α) p.val le_rfl X.D.ω u (e q)

/-- Identify each auxiliary quotient with the ordered product of the two
packet quotients, including their measures and the values of the tests. -/
def TargetTest (k : SchwartzBruhat (A.X × B.X)) (v : Y.tests.Test) : Prop :=
  ∀ δ j,
    let a := (O.pos (C.row δ)).term j.1
    let b := (O.neg (C.row δ)).term j.2
    let p := (C.target δ j).val
    letI := a.space
    letI := b.space
    SFinite a.ν ∧ SFinite b.ν ∧
    ∃ e : LeftQuotient (MulAction.stabilizer A.identity.toSubgroup a.x) ×
          LeftQuotient (MulAction.stabilizer B.identity.toSubgroup b.x) ≃ᵐ
        LeftQuotient (neutralPoints (Y.S.projection p).i),
      MeasurePreserving e (a.ν.prod b.ν) (Y.S.measures p).ν ∧
      ∀ q : LeftQuotient (MulAction.stabilizer A.identity.toSubgroup a.x) ×
          LeftQuotient (MulAction.stabilizer B.identity.toSubgroup b.x),
        a.weight * b.weight *
          k (ActionOrbital.orbitFunction A.identity.toSubgroup a.x id q.1,
             ActionOrbital.orbitFunction B.identity.toSubgroup b.x id q.2) =
        (C.scale δ : ℂ) * Y.E.restriction Y.S.χ Y.S.action p (Y.S.projection p) v (e q)

end Classes

/-- Identify both raw sums. The comparison of arbitrary transversals with
normalized matching then gives equivalence of the two matching relations. -/
def OrderedOrbitalStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    {L A B : LocalGroup.{g}} {O : OrderedOrbits L A B} {m : LocalMatching X Y}
    (C : O.Classes m) {f : SchwartzBruhat L.X} {u : X.tests.Test}
    {k : SchwartzBruhat (A.X × B.X)} {v : Y.tests.Test},
    C.SourceTest f u → C.TargetTest k v →
      (∀ δ, L.orbital (O.source (C.row δ)) f = (C.scale δ : ℂ) *
        Transfer.transferSum X.D (Transfer.rawFactor m.A) δ.val (m.reps δ) u ∧
        O.target (C.row δ) k = (C.scale δ : ℂ) *
          Transfer.stableOrbitalIntegral Y.S δ.val (Y.S.representatives δ.val) v) ∧
      (Transfer.Matches m.A u v → O.Matches f k) ∧
      (Transfer.MatchingStatement.{b} → (O.Matches f k ↔ Transfer.Matches m.A u v))

end Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
