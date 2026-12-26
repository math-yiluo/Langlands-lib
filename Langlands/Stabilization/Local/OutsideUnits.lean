import Langlands.Stabilization.Local.UnitMass
import Langlands.Stabilization.Local.AdelicInduction
import Langlands.Stabilization.Conventions.Hyperspecial
import Mathlib.Algebra.BigOperators.Finprod

/-! # The product of stable unit integrals outside the level in MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.OutsideUnits

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Spectral AdelicInduction
open Langlands.AlgebraicGeometry.PointTopology Weighted Conventions
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- A two-sided hyperspecial unit, retaining the witnesses of `mwHyperspecial`. -/
structure Level (X : SourceSpace k) where
  P : PinnedLevel X.G
  U : Endoscopy.Weighted.TwistedUnit (rationalTwist X.α)
  integral : U.K = P.model.integralPoints
  correct : P.correctable (X.α ≪≫ X.G.innerIso U.origin)

variable {X : SourceSpace k} (L : Level X)

def Level.coset : Set (rationalPoints X.G) :=
  (· * L.U.origin) '' (L.U.K : Set (rationalPoints X.G))

def Level.unit : HarmonicAnalysis.SchwartzBruhat (rationalPoints X.G) :=
  UnitMass.test X L.coset
    ⟨(L.U.isCompact.image (continuous_mul_const L.U.origin)).isClosed,
      isOpenMap_mul_right L.U.origin _ L.U.isOpen⟩
    (L.U.isCompact.image (continuous_mul_const L.U.origin))

end Local

variable {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)}

abbrev Away (V : Finset (FinitePlace F)) := {v : FinitePlace F // v ∉ V}

/-- A rational class with its localized strongly regular points and stable
measures at every finite place outside the level. The level may vary with
the global twisted group. -/
structure Class (V : Finset (FinitePlace F)) where
  H : GroupScheme (Spec (CommRingCat.of F))
  [aff : IsAffine H.X.left]
  [ft : LocallyOfFiniteType H.X.hom]
  D : AdelicTwist F H
  quasiSplit : IsQuasiSplit H
  inner : GeometricallyInner D.theta.asIso
  trivial : D.omega = 1
  δ : Regular D.theta.asIso
  A : ∀ v : Away V, Component D v.val
  R : ∀ v, StableSource (A v).X
  L : ∀ v, Level (A v).X
  p : ∀ v, Regular (A v).X.α
  base : ∀ v, rationalPoints.map (A v).iso.hom (p v).val =
    baseChangeBasePoint (Spec.algebraMap F (FiniteCompletion F v.val)) H δ.val

attribute [instance] Class.aff Class.ft

namespace Class
variable (B : Class V)

def factor (v : Away V) : ℂ :=
  let X := (B.A v).X
  stableRow X.tests (sourceRows X (B.R v)) (B.p v) (X.tests.classOf (B.L v).unit)

def volume (v : Away V) : ℝ :=
  UnitMass.stableMass (B.A v).X (B.R v) (B.L v).coset (B.p v)

/-- The measure normalization at almost all places. -/
def Restricted : Prop := Function.HasFiniteMulSupport B.volume

def outside : ℂ := ∏ᶠ v, B.factor v
def mass : ℝ := ∏ᶠ v, B.volume v

def Meets : Prop :=
  ∀ v, ∃ y ∈ (B.L v).coset, geometricConjugate (B.A v).X.α (B.p v).val y

def Unramified : Prop := ∀ v, (B.p v).val ∈ (B.L v).coset

end Class

/-- Outside the level the complex orbital product is the convergent
product of nonnegative real volumes. A rational point integral at every
outside place makes the whole positively weighted class sum nonzero. -/
def Statement : Prop :=
  UnitMass.Statement.{0} → SourceStabilityLaws.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)},
    (∀ B : Class V, B.Restricted →
      (∀ v, B.factor v = (B.volume v : ℂ)) ∧
      HasProd B.factor B.outside ∧ B.outside = (B.mass : ℂ) ∧
      0 ≤ B.mass ∧ (0 < B.mass ↔ B.Meets) ∧ (B.Unramified → 0 < B.mass)) ∧
    ∀ {J : Type} (T : Finset J) (B : J → Class V) (a : J → ℝ),
      (∀ j ∈ T, (B j).Restricted ∧ 0 ≤ a j) →
      (∃ j ∈ T, (B j).Unramified ∧ 0 < a j) →
      (∑ j ∈ T, (a j : ℂ) * (B j).outside) = ((∑ j ∈ T, a j * (B j).mass : ℝ) : ℂ) ∧
      0 < ∑ j ∈ T, a j * (B j).mass ∧
      (∑ j ∈ T, (a j : ℂ) * (B j).outside) ≠ 0

end Langlands.Stabilization.Local.OutsideUnits
