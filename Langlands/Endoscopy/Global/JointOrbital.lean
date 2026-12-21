import Langlands.Endoscopy.Global.JointTests
import Langlands.Endoscopy.Global.LocalMatching
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Joint orbital integrals at infinity -/

noncomputable section

open MeasureTheory
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Stabilization.Geometric Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Global.InfiniteData

variable {F : Type} [Field F] [NumberField F] {A : InfiniteData F}

attribute [local instance] Component.pointTopology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- A strongly regular point at each infinite place, including its component label. -/
abbrev Index (A : InfiniteData F) := ∀ w, (A w).Index

abbrev Cosets (p : A.Index) := ∀ w, LeftQuotient ((A w).stabilizer (p w).1 (p w).2)

/-- The tuple of conjugates obtained from a tuple of cosets. -/
def point (p : A.Index) (x : Cosets p) : A.Points (fun w => (p w).1) := fun w =>
  ((A w).ordinary (p w).1).orbitFunction (p w).2.val id (x w)

/-- Restriction to a product of rational orbits. -/
def restrictOrbit (p : A.Index) : A.Test →ₗ[ℂ] (Cosets p → ℂ) where
  toFun f x := (f (fun w => (p w).1)).val (point p x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictOrbit_pure (p : A.Index) (f : ∀ w, (A w).Test) (x : Cosets p) :
    restrictOrbit p (A.pure f) x = ∏ w, (A w).restrictOrbit (p w).1 (p w).2 (f w) (x w) := by
  apply Finset.prod_congr rfl
  intro w _
  change (f w (p w).1).val (((A w).ordinary (p w).1).orbitFunction (p w).2.val id (x w)) = _
  generalize x w = y
  induction y using Quotient.inductionOn with | h g => rfl

/-- Product of local half-discriminants in complex scalars. -/
def weight (p : A.Index) : ℂ := ∏ w, ((A w).weight (p w).1 (p w).2 : ℂ)

theorem weight_ne_zero (p : A.Index) : weight p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => Complex.ofReal_ne_zero.mpr
    ((A w).weight_pos (p w).1 (p w).2).ne'

variable (a : ∀ w, (A w).OrbitalInputs)

/-- Take the product of the same local quotient measures used individually. -/
def quotient (p : A.Index) : Measure (Cosets p) :=
  Measure.pi fun w => (a w).measures.quotient (p w).1 (p w).2

/-- Analytic conditions on the measures, including convergence on joint smooth tests. -/
structure Integrals : Prop where
  sigmaFinite : ∀ w (s : (A w).Index), SigmaFinite ((a w).measures.quotient s.1 s.2)
  converges : ∀ p (f : A.Test), Integrable (restrictOrbit p f) (quotient a p)

namespace Integrals

variable {a} (h : Integrals a)

/-- The joint classical integral over a product of centralizer quotients. -/
def classical (h : Integrals a) (p : A.Index) : A.Test →ₗ[ℂ] ℂ :=
  integrateForms (quotient a p) (restrictOrbit p) (h.converges p)

/-- Normalization multiplies the classical integral by the product of the weights. -/
def orbital (h : Integrals a) (p : A.Index) : A.Test →ₗ[ℂ] ℂ := weight p • h.classical p

def tests (h : Integrals a) : Tests.{0,0} where
  Test := A.Test
  haar := measureFrame
  Index := A.Index
  orbital := h.orbital

theorem classical_pure (p : A.Index) (f : ∀ w, (A w).Test) :
    h.classical p (A.pure f) = ∏ w, (a w).classical (p w) (f w) := by
  let nu := fun w => (a w).measures.quotient (p w).1 (p w).2
  have : ∀ w, SigmaFinite (nu w) := fun w => h.sigmaFinite w (p w)
  change (∫ x, restrictOrbit p (A.pure f) x ∂Measure.pi nu) = _
  simp_rw [restrictOrbit_pure]
  exact integral_fintype_prod_eq_prod («μ» := nu)
    (fun w => (A w).restrictOrbit (p w).1 (p w).2 (f w))

theorem orbital_pure (p : A.Index) (f : ∀ w, (A w).Test) :
    h.orbital p (A.pure f) = ∏ w, (a w).orbital (p w) (f w) := by
  change weight p * h.classical p (A.pure f) = _
  rw [h.classical_pure, weight, ← Finset.prod_mul_distrib]
  rfl

end Integrals

variable (b : ∀ w, (A w).StableInputs)

/-- Product of rational class transversals inside the indicated stable classes. -/
def representatives (p : A.Index) : Finset (∀ w, (A w).Reg (p w).1) :=
  Fintype.piFinset fun w => ((b w).R (p w).1 (p w).2).reps

variable (k : Integrals (fun w => (b w).toOrbitalInputs))

/-- The classical sum over rational classes in the stable class. -/
def stableClassical (k : Integrals (fun w => (b w).toOrbitalInputs)) (p : A.Index) :
    A.Test →ₗ[ℂ] ℂ := ∑ r ∈ representatives b p, k.classical (fun w => ⟨(p w).1, r w⟩)

/-- Stable product integral with the weight of the original point. -/
def stable (k : Integrals (fun w => (b w).toOrbitalInputs)) (p : A.Index) :
    A.Test →ₗ[ℂ] ℂ := weight p • stableClassical b k p

def stableTests (k : Integrals (fun w => (b w).toOrbitalInputs)) : Tests.{0,0} where
  Test := A.Test
  haar := measureFrame
  Index := A.Index
  orbital := stable b k

theorem stableClassical_pure (p : A.Index) (f : ∀ w, (A w).Test) :
    stableClassical b k p (A.pure f) = ∏ w, (b w).classical (p w) (f w) := by
  simp only [stableClassical, LinearMap.sum_apply, k.classical_pure,
    LocalTestData.StableInputs.classical, LocalTestData.Measures.stableClassical]
  exact (Finset.prod_univ_sum (fun w => ((b w).R (p w).1 (p w).2).reps)
    (fun w r => (b w).toOrbitalInputs.classical ⟨(p w).1, r⟩ (f w))).symm

theorem stable_pure (p : A.Index) (f : ∀ w, (A w).Test) :
    stable b k p (A.pure f) = ∏ w, (b w).orbital (p w) (f w) := by
  change weight p * stableClassical b k p (A.pure f) = _
  rw [stableClassical_pure, weight, ← Finset.prod_mul_distrib]
  rfl

end Langlands.Endoscopy.Global.InfiniteData
