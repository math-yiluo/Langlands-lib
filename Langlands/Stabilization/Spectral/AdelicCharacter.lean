import Langlands.Global.AdelicTestConvolution
import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.LinearAlgebra.FiniteRankTrace
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Twisted characters of adelic representations on compact-finite tests -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints Automorphic.GroupSchemeFunctions

universe u v

/-- Coordinates given by a rational origin on a twisted space, with an
archimedean compact subgroup for the tests. -/
structure AdelicTwist (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] where
  dim : ℕ
  smooth : SmoothOfRelativeDimension dim G.X.hom
  theta : Aut G
  omega : AdelicGroupPoints F G →* Circle
  continuous_omega : Continuous omega
  rational_omega : ∀ g ∈ rationalSubgroup F G, omega g = 1
  K : Subgroup (InfiniteAdelicGroupPoints F G)
  compact : IsCompact (K : Set (InfiniteAdelicGroupPoints F G))

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G

/-- A smooth compactly supported test in the coordinate `x ↦ xδ`, finite
under both left and right translation by the chosen compact in the group coordinate. -/
def AdelicTwist.Test (D : AdelicTwist F G) :=
  {h : A → ℂ // IsAdelicTestFunction F G h ∧
    IsInfiniteSubgroupFiniteFunction F G D.K h ∧
    IsInfiniteSubgroupFiniteFunction F G D.K (fun x => h x⁻¹)}

/-- The free unital complex algebra whose generators act by the integrated tests. -/
abbrev AdelicTwist.TestAlgebra (D : AdelicTwist F G) := FreeAlgebra ℂ D.Test

/-- An adelic representation with the operator of the rational origin and
finite-rank weak integrals on the test space. -/
structure AdelicOmegaRep (D : AdelicTwist F G) where
  V : Type v
  [add : AddCommGroup V]
  [module : Module ℂ V]
  [topology : TopologicalSpace V]
  [topAdd : IsTopologicalAddGroup V]
  [topSMul : ContinuousSMul ℂ V]
  [hausdorff : T2Space V]
  [dual : SeparatingDual ℂ V]
  rho : A →* (V →L[ℂ] V)
  continuous_action : Continuous fun p : A × V => rho p.1 p.2
  twist : V ≃L[ℂ] V
  covariance : ∀ (x : A) (v : V),
    rho (TraceFormula.AdelicGroupAutomorphism.adelicAut F D.theta x) (twist v) =
      (D.omega x : ℂ) • twist (rho x v)
  integrals : ∀ h : D.Test, ∃ T : V →L[ℂ] V, T.toLinearMap ∈ finiteRankEnd V ∧
    ∀ (v : V) (l : V →L[ℂ] ℂ), l (T v) =
      ∫ x : A, h.val x * l (rho x v) ∂Measure.haar

namespace AdelicOmegaRep

attribute [instance] add module topology topAdd topSMul hausdorff dual

variable {D : AdelicTwist F G} (π : AdelicOmegaRep.{u,v} D)

/-- The integrated ordinary test operator, determined by its matrix coefficients. -/
def integrated (h : D.Test) : π.V →L[ℂ] π.V := (π.integrals h).choose

/-- The algebraic span of the images of all ordinary test operators. -/
def core : Submodule ℂ π.V := ⨆ h : D.Test, (π.integrated h).toLinearMap.range

/-- The same integral with its codomain restricted to the test-generated space. -/
def intoCore (h : D.Test) : π.V →ₗ[ℂ] π.core :=
  (Submodule.inclusion (show (π.integrated h).toLinearMap.range ≤ π.core from
    le_iSup (fun k : D.Test => (π.integrated k).toLinearMap.range) h)).comp
    (π.integrated h).toLinearMap.rangeRestrict

/-- Action of words of tests on the core by ordinary convolution operators. -/
def action : D.TestAlgebra →ₐ[ℂ] Module.End ℂ π.core :=
  FreeAlgebra.lift ℂ fun h => (π.intoCore h).comp π.core.subtype

instance coreModule : Module D.TestAlgebra π.core :=
  Module.compHom π.core π.action.toRingHom

instance coreTower : IsScalarTower ℂ D.TestAlgebra π.core where
  smul_assoc c a x := by
    change π.action (c • a) x = c • π.action a x
    rw [map_smul]
    rfl

/-- Irreducibility in the test-module realization, with the ordinary test images
generating a dense subspace of the continuous representation. -/
def IsIrreducible : Prop := Dense (π.core : Set π.V) ∧ IsSimpleModule D.TestAlgebra π.core

/-- The operator of a twisted test restricted to the core. Only the composite
has to preserve this space. -/
def twistedOperator (h : D.Test) : finiteRankEnd π.core :=
  ⟨(π.intoCore h).comp (π.twist.toLinearEquiv.toLinearMap.comp π.core.subtype), by
    have : IsNoetherian ℂ (π.integrated h).toLinearMap.range :=
      (π.integrals h).choose_spec.1
    have hfin : (π.intoCore h).HasNoetherianRange :=
      LinearMap.HasNoetherianRange.of_isNoetherian_rng.comp_left _
    exact hfin.comp_right _⟩

/-- Twisted trace of `h` in the rational-origin coordinate, with left Haar measure. -/
def character (h : D.Test) : ℂ := FiniteRankEnd.trace (π.twistedOperator h)

end AdelicOmegaRep

end Langlands.Stabilization.Spectral
