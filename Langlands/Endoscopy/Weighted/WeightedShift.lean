import Langlands.Endoscopy.Weighted.EquisingularComparison
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursion

/-! # Central shift expansions of the ordinary, stable and endoscopic forms -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w r

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)}
variable {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {A B : Tests.{u,v}}

/-- A root basis sum for the coefficient in the deformation estimate.
The scalar is the signed covolume in the root basis formula. -/
structure BasisSum (P : Finset (I → ℤ)) where
  rank : ℕ
  Family : Type
  [finite : Fintype Family]
  roots : Family → Fin rank → I → ℤ
  permitted : ∀ k, Permitted P (roots k)
  scalar : Family → ℝ

attribute [instance] BasisSum.finite

def BasisSum.value (b : BasisSum S) : Torus F I → ℂ :=
  ∑ k, (b.scalar k : ℂ) • monomial (b.roots k)

/-- Data at the starting Levi and its overgroups, including the geometric
orbital generators, induction maps and intermediate weighted integrals. -/
structure WeightedDescent (A : Tests.{u,v}) (S : Finset (I → ℤ)) where
  diagram : LeviDiagram S
  top : diagram.Ambient
  generators : Set (Dist A)
  form : diagram.Ambient → Ordinary A
  target : diagram.Ambient → Tests.{u,v}
  induce : ∀ l, Dist A →ₗ[ℂ] Dist (target l)
  inducedForm : ∀ h l, Ordinary (target (diagram.larger h l))
  coefficient : Dist A → ∀ l, BasisSum (diagram.roots l)
  positive : ∀ γ ∈ generators, ∀ h l, 0 < (coefficient γ (diagram.larger h l)).rank

namespace WeightedDescent
variable (D : WeightedDescent A S)

abbrev space := Submodule.span ℂ D.generators

/-- Descent of the induced orbital distribution at the unit test, II.4.1(1). -/
def Descends : Prop :=
  ∀ γ ∈ D.space, ∀ h l,
    (D.inducedForm h l).r (D.induce (D.diagram.larger h l) γ) =
      ∑ j : D.diagram.Partner h l, (D.diagram.d h l j : ℂ) *
        (D.form (D.diagram.partner h l j)).r γ

/-- The deformation sum of II.1.5(3) with diagonal coefficient one. -/
def deformation (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (h : D.diagram.Ambient) (a : Torus F I) : ℂ :=
  (D.form h).r (shift a γ) + ∑ l : D.diagram.Term h,
    (D.coefficient γ (D.diagram.larger h l)).value a *
      (D.inducedForm h l).r (D.induce (D.diagram.larger h l) (shift a γ))

/-- A positive-power bound on orbital generators in general position. -/
def Estimate (shift : Torus F I → Module.End ℂ (Dist A)) (d : Torus F I → ℝ) : Prop :=
  ∀ γ ∈ D.generators, ∀ h, ∃ e C : ℝ, 0 < e ∧ 0 < C ∧
    ∀ᶠ a in 𝓝 1, (∀ α ∈ S, eval α a ≠ 1) →
      ‖(D.form h).r γ - D.deformation shift γ h a‖ ≤ C * d a ^ e

/-- Ordinary deformation and descent inputs for a specified top form. -/
def Realizes (R : Ordinary A) (shift : Torus F I → Module.End ℂ (Dist A))
    (d : Torus F I → ℝ) : Prop :=
  D.form D.top = R ∧ D.Descends ∧ D.Estimate shift d ∧
  ∀ a, ∀ γ ∈ D.space, shift a γ ∈ D.space

end WeightedDescent

/-- Reconstruction at every ambient Levi and extension to the geometric span. -/
def OrdinaryShiftStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ (A : Tests.{u,v}) (R : Ordinary A) (D : WeightedDescent A S)
      (shift : Torus F I → Module.End ℂ (Dist A)), D.Realizes R shift d →
      (∀ γ ∈ D.generators, ∀ h,
        let u := D.diagram.approximate (fun l => (D.coefficient γ l).value (F := F))
          (fun l => (D.form l).r γ) (D.diagram.roots h).card h
        u - (fun _ => (D.form h).r γ) ∈ positiveSpan F (D.diagram.roots h) ∧
        Equivalent S d (fun a => (D.form h).r (shift a γ)) u) ∧
      ∀ γ ∈ D.space, Expansion S d (fun a => R.r (shift a γ)) (R.r γ)

/-- One choice of lifts at an auxiliary node. The finite set of cosets can
depend on the unshifted distribution and must work uniformly near one. -/
def Auxiliary.ShiftData (D : Auxiliary B) (S : Finset (I → ℤ)) (d : Torus F I → ℝ)
    (shift : Torus F I → Module.End ℂ (Dist B)) (δ : Dist B) : Prop :=
  ∃ (P : Finset D.C) (W : WeightedDescent D.aux S)
    (liftShift : Torus F I → Module.End ℂ (Dist D.aux)),
    D.DisjointCells P ∧ D.Resolves P δ ∧
    (∀ᶠ a in 𝓝 1, D.Resolves P (shift a δ)) ∧ W.Realizes D.ordinary liftShift d ∧
    ∀ x ∈ P, D.atCenter x δ ∈ W.space ∧
      ∀ᶠ a in 𝓝 1, D.atCenter x (shift a δ) = liftShift a (D.atCenter x δ)

/-- Induction through the auxiliary averages, stable subtraction and final sum. -/
def StableShiftStatement : Prop :=
  ∀ (F : Type r) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ (B : Tests.{u,v}) (E : Tower.{u,v,w} B)
      (shift : Torus F I → Module.End ℂ (Dist B)) (δ : Dist B),
      (∀ n, (E.data n).ShiftData S d shift δ) →
      (∀ n, Expansion S d (fun a => (E.data n).average (shift a δ)) ((E.data n).average δ)) ∧
      (∀ n, Expansion S d (fun a => E.s n (shift a δ)) (E.s n δ)) ∧
      ∀ (Q : Type w) [Fintype Q] (root : Q → E.Node) (weight : Q → ℚ),
        Expansion S d (fun a => E.rE root weight (shift a δ)) (E.rE root weight δ)

/-- Weighted germ expansions before pullback to the twisted split center. -/
def WeightedShiftStatement : Prop :=
  OrdinaryShiftStatement.{u,v,r} ∧ StableShiftStatement.{u,v,w,r}

end Langlands.Endoscopy.Weighted.Unramified
