import Langlands.Stabilization.Global.LocalTraceInterpolation
import Langlands.Stabilization.Spectral.FiniteRankSeparation

/-! # Interpolating lifted traces through standard modules on compact-finite tests -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global

universe i z y

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {U Q : Submodule ℂ (H → ℂ)}

/-- Ordinary tests mapping to a left ideal in a unital algebra, as for the
convolution algebra inside its unitization. -/
structure TestIdeal (U : Submodule ℂ (H → ℂ)) where
  A : Type
  [ring : Ring A]
  [algebra : Algebra ℂ A]
  incl : U →ₗ[ℂ] A
  left : ∀ (a : A) (f : U), ∃ g : U, incl g = a * incl f

attribute [instance] TestIdeal.ring TestIdeal.algebra

/-- A simple module embedded in the Hilbert space. Each test maps the entire
space into a finite-dimensional part of this module. -/
structure TestCore (D : TestIdeal U) (π : TestAction.{z} M U) where
  V : Type z
  [add : AddCommGroup V]
  [complex : Module ℂ V]
  [action : Module D.A V]
  [tower : IsScalarTower ℂ D.A V]
  [simple : IsSimpleModule D.A V]
  emb : V →ₗ[ℂ] π.V
  injective : Function.Injective emb
  intertwine : ∀ (f : U) (x : V), π.act f (emb x) = emb (D.incl f • x)
  finite : ∀ f : U, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧
    ∀ x, π.act f x ∈ S.map emb
  active : ∃ f : U, DistribSMul.toLinearMap ℂ V (D.incl f) ≠ 0

attribute [instance] TestCore.add TestCore.complex TestCore.action TestCore.tower TestCore.simple

/-- Standard characters expanded in the irreducible characters, allowing
strictly lower composition factors. Rows are indexed by the labels of all the
inducing blocks under consideration. -/
structure StandardTraces (M : HaarData H) (U : Submodule ℂ (H → ℂ)) (I : Type i) where
  ideal : TestIdeal U
  J : Type
  [finite : Fintype J]
  π : J → TestAction.{z} M U
  core : ∀ j, TestCore ideal (π j)
  disjoint : Pairwise fun j k => ¬ Nonempty ((core j).V ≃ₗ[ideal.A] (core k).V)
  B : Type
  [blocks : Fintype B]
  block : B → EssentialBlock
  head : (Σ b, (block b).Label) ↪ J
  weight : J → ℝ
  mult : (Σ b, (block b).Label) → J → ℕ
  diagonal : ∀ a, mult a (head a) = 1
  lower : ∀ a j, mult a j ≠ 0 → j ≠ head a → weight j < weight (head a)
  Ω : Type
  [outer : Fintype Ω]
  [nonempty : Nonempty Ω]
  action : Ω → H ≃ₜ* H
  orbit : (Σ b, ↥(block b).selected) → I
  row : I → Ω → (Σ b, ↥(block b).selected)
  belongs : ∀ i ω, orbit (row i ω) = i

attribute [instance] StandardTraces.finite StandardTraces.blocks StandardTraces.outer
  StandardTraces.nonempty

namespace StandardTraces
variable {I : Type i} (A : StandardTraces.{i,z} M U I)

def average (f : U) : H → ℂ :=
  fun x => (Fintype.card A.Ω : ℂ)⁻¹ * ∑ ω, f.val (A.action ω x)

def standard (a : Σ b, (A.block b).Label) (f : U) : ℂ :=
  ∑ j, (A.mult a j : ℂ) * operatorTrace ((A.π j).act f)

def raw (r : Σ b, ↥(A.block b).selected) (f : U) : ℂ :=
  ∑ a : (A.block r.1).Label, RGroup.trace a r.2.val⁻¹ * A.standard ⟨r.1,a⟩ f

/-- The lifted character on the actual averaged test is the normalized orbit
sum of the standard expansions. -/
def Realizes (T : I → LiftedTrace M Q) : Prop :=
  ∀ f : U, ∃ h : A.average f ∈ Q, ∀ i,
    (T i).value ⟨A.average f, h⟩ = (Fintype.card A.Ω : ℂ)⁻¹ * ∑ ω, A.raw (A.row i ω) f

end StandardTraces

/-- Interpolation first for irreducibles on ordinary tests, then for the
selected lifted orbits on symmetric tests. -/
def StandardTraceInterpolationStatement : Prop :=
  Spectral.FiniteRankSeparationStatement.{0,z,0} →
  LocalTraceInterpolationStatement.{0,0,0,0,0} →
  ∀ {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {U : Submodule ℂ (H → ℂ)} {I : Type i} (A : StandardTraces.{i,z} M U I),
    (∀ c : A.J → ℂ, ∃ f : U, ∀ j, operatorTrace ((A.π j).act f) = c j) ∧
    (∀ c : (Σ b, (A.block b).Label) → ℂ, ∃ f : U, ∀ a, A.standard a f = c a) ∧
    ∀ {Q : Submodule ℂ (H → ℂ)} (T : I → LiftedTrace.{y} M Q),
      A.Realizes T → ∀ c : I → ℂ, ∃ f : Q, ∀ i, (T i).value f = c i

end Langlands.Stabilization.Global
