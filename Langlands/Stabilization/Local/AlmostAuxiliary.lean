import Langlands.Stabilization.Local.AuxiliaryDetection
import Langlands.Stabilization.Local.Weighted.SourceExtension

/-! # Auxiliary inversion for almost compact orbital classes, MW X.3.5 -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy.SimultaneousTransfer Weighted HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} {Y : StableSpace F}

/-- The left-hand orbital sum of X.3.5 (1) for an almost compact class. -/
def almostAuxiliaryValue (A : LocalMatching M Y) (p : A.N.rows Y.E) :
    (sourceChart M).almost.Q →ₗ[ℂ] ℂ :=
  ∑ i ∈ (NormData.consistent (A.reps p)).reps,
    (A.N.extend Y.E A.A.Δ p.val i.val * (M.D.index i : ℂ)⁻¹) • (sourceChart M).almost.eval i

/-- Each row is concentrated at a single height. In particular, every pair of
auxiliary evaluations can be computed on one common compact class. -/
def AlmostAuxiliaryRestriction : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching M Y) (p : A.N.rows Y.E),
    (∀ z : M.tests.Q, almostAuxiliaryValue A p ((sourceChart M).ofCompact z) =
      auxiliaryValue A p z) ∧
    (∃ h : HeightImage M.α, ∀ b x, auxiliaryValue A p ((sourceChart M).component b x) =
      point b h * almostAuxiliaryValue A p x) ∧
    ∀ {V : StableSpace F} (B : LocalMatching M V) (q : B.N.rows V.E)
      (x : (sourceChart M).almost.Q), ∃ z : M.tests.Q,
        auxiliaryValue A p z = almostAuxiliaryValue A p x ∧
        auxiliaryValue B q z = almostAuxiliaryValue B q x

/-- Recover a multiplier locally on the detectable locus of the constant term. -/
def AlmostAuxiliaryRecovery : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching M Y) (laws : DescentLaws.{u}), A.rows.ExistsMatches →
    ∀ (L : SourceLevi G M) (f : G.tests.Q) (x : (sourceChart M).almost.Q)
      (s : A.N.rows Y.E → ℂ),
      (∀ p, almostAuxiliaryValue A p x = s p * auxiliaryValue A p (L.constant laws f)) →
      IsLocallyConstant (fun p : {p : A.N.rows Y.E // auxiliaryValue A p (L.constant laws f) ≠ 0} =>
        s p.val)

/-- The elliptic coordinates separate almost compact classes. -/
def AlmostAuxiliarySeparation : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)
    (laws : DescentLaws.{u}), NonarchimedeanStatement (Z.diagram laws) (Z.rows laws) →
    ∀ x y : (sourceChart Z.X).almost.Q,
      x = y ↔ ∀ (e : Z.Ell) (p : (Z.main e).N.rows (Z.Y (Z.top e)).E),
        almostAuxiliaryValue (Z.main e) p x = almostAuxiliaryValue (Z.main e) p y

/-- Height localization and inversion on the almost compact source. -/
def AlmostAuxiliaryStatement : Prop :=
  AlmostAuxiliaryRestriction.{u} ∧ AlmostAuxiliaryRecovery.{u} ∧ AlmostAuxiliarySeparation.{u,w}

end Langlands.Stabilization.Local
