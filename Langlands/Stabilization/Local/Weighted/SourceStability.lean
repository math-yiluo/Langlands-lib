import Langlands.Stabilization.Local.Weighted.StableGerm
import Langlands.Stabilization.Local.Weighted.WeightedTransfer
import Langlands.Endoscopy.GeometricTransfer.FiniteOrbits

/-! # Stable and strongly regular inputs on the p-adic source -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (A : SourceSpace F)

/-- Quasi-split inner source with trivial character and compatible measures
on geometrically conjugate neutral tori. -/
structure StableSource where
  quasiSplit : IsQuasiSplit A.G
  inner : GeometricallyInner A.α
  trivial : A.D.ω = 1
  coherent : A.D.Coherent
  tori : ∀ (p q : Regular A.α)
    (e : neutralPoints (A.D.model p).i ≃ₜ* neutralPoints (A.D.model q).i)
    (x : rationalPoints (geometricGroup A.G)),
    (∀ a, baseChangeBasePoint (toAlgebraicClosure F) A.G (e a).val =
      x⁻¹ * baseChangeBasePoint (toAlgebraicClosure F) A.G a.val * x) →
    MeasurePreserving e (A.D.neutral p).dh (A.D.neutral q).dh
  classes : ∀ p : Regular A.α, StableRepresentatives A.α p

/-- Unit coefficients on a transversal of the rational orbits in a stable class. -/
def sourceRows (R : StableSource A) (p : A.tests.Index) : A.tests.Index →₀ ℂ :=
  ∑ r ∈ (R.classes p).reps, Finsupp.single r 1

/-- The stable part of the geometric distribution space. -/
def stableSourceGeom (R : StableSource A) : Submodule ℂ (Dist A.tests) :=
  sourceGeom A ⊓ stableDual A.tests (sourceRows A R)

variable {M X : SourceSpace F} (L : SourceLevi X M)

/-- Union of rational Levi orbits of points strongly regular also in the ambient space. -/
def regularOrbits (R : Set L.L.regular) : Set (rationalPoints M.G) :=
  {x | ∃ r ∈ R, (rationalTwist M.α).IsConjugate ⊤ r.val.val x}

/-- Strongly regular support, tested on compact representatives against a
finite union of rational orbits. -/
def regularGeom : Submodule ℂ (Dist M.tests) where
  carrier := {T | ∃ R : Set L.L.regular, R.Finite ∧ T ∈
    onSet (A := M.tests) (schwartzBruhatSubmodule (rationalPoints M.G)).subtype id
      (regularOrbits L R)}
  zero_mem' := ⟨∅, Set.finite_empty, Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨R, hr, ha⟩ ⟨S, hs, hb⟩
    refine ⟨R ∪ S, hr.union hs, Submodule.add_mem _ ?_ ?_⟩
    · apply onSet_mono _ _ _ ha
      rintro x ⟨r, h, hx⟩
      exact ⟨r, Or.inl h, hx⟩
    · apply onSet_mono _ _ _ hb
      rintro x ⟨r, h, hx⟩
      exact ⟨r, Or.inr h, hx⟩
  smul_mem' := by
    rintro c a ⟨R, hr, ha⟩
    exact ⟨R, hr, Submodule.smul_mem _ c ha⟩

/-- Restore both measure lines on a specified space of distributions. -/
def measuredValue (M X : SourceSpace F) (D : Submodule ℂ (Dist M.tests))
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests) :
    D ⊗[ℂ] HaarLine.DualMes (rationalPoints M.G) →ₗ[ℂ]
      Module.Dual ℂ (X.tests.Q ⊗[ℂ] HaarLine.Mes (rationalPoints X.G)) :=
  (HaarLine.testCoord X.D.dg X.tests.Q).toLinearMap.dualMap.comp
    (I.comp (D.subtype.comp (HaarLine.distCoord M.D.dg D).toLinearMap))

/-- Equality on the indicated distribution space with its dual Haar line. -/
def MeasuredAgreement (M X : SourceSpace F) (D : Submodule ℂ (Dist M.tests))
    (I J : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ T f, measuredValue M X D I T f = measuredValue M X D J T f

/-- Stability in the ambient test on the specified distribution space. -/
def MeasuredStability (M X : SourceSpace F) (R : StableSource X)
    (D : Submodule ℂ (Dist M.tests)) (I : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ δ f, HaarLine.testCoord X.D.dg X.tests.Q f ∈ stableKernel X.tests (sourceRows X R) →
    measuredValue M X D I δ f = 0

end Langlands.Stabilization.Local.Weighted
