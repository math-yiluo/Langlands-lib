import Langlands.Endoscopy.SimultaneousTransfer
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Local orbital test quotients, regular lifts and transfer -/

noncomputable section
open Filter
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v

/-- The dual in the chosen Haar coordinates of `A`. -/
abbrev Dist (A : Tests.{u,v}) := Module.Dual ℂ A.Q

variable (A : Tests.{u,v})

/-- The filter is on the regular indices. Its sets contain the regular part of
some invariant neighborhood of the specified semisimple support. -/
def vanishing (L : Filter A.Index) : Submodule ℂ A.Q where
  carrier := {f | ∀ᶠ i in L, A.eval i f = 0}
  zero_mem' := Eventually.of_forall fun i => map_zero _
  add_mem' := by
    intro f g hf hg
    exact (hf.and hg).mono fun i hi => by rw [map_add, hi.1, hi.2, add_zero]
  smul_mem' := by
    intro c f hf
    exact hf.mono fun i hi => by rw [map_smul, hi, smul_zero]

/-- The local invariant or stable test quotient of MW I.5.1 or I.5.4. -/
abbrev LocalTests (L : Filter A.Index) := A.Q ⧸ vanishing A L

/-- Distributions factoring through the local quotient. -/
def geometricAt (L : Filter A.Index) : Submodule ℂ (Dist A) :=
  (vanishing A L).dualAnnihilator

/-- Finite sums of local distributions, with the filters indexed by semisimple classes. -/
def geometric {C : Type*} (L : C → Filter A.Index) : Submodule ℂ (Dist A) :=
  ⨆ c, geometricAt A (L c)

/-- Regular distributions supported on the indicated set of indices. -/
def regularSpan (U : Set A.Index) : Submodule ℂ (Dist A) :=
  Submodule.span ℂ (A.eval '' U)

/-- Testwise agreement near the class, with values in the specified local dual.
Only the restriction of this germ to regular distributions is prescribed. -/
def IsGerm (L : Filter A.Index) (g : Dist A →ₗ[ℂ] Dist A) : Prop :=
  LinearMap.range g ≤ geometricAt A L ∧
  ∀ f : A.Q, ∀ᶠ i in L, g (A.eval i) f = A.eval i f

/-- Regular points in `V` detect the local quotient. -/
def Detects (L : Filter A.Index) (V : Set A.Index) : Prop :=
  ∀ f : A.Q, (∀ᶠ i in L, i ∈ V → A.eval i f = 0) → f ∈ vanishing A L

/-- A dense locus detects the local quotient if the neighborhood filter has
an open basis and the regular orbital integrals are continuous. -/
def DenseDetectionStatement : Prop :=
  ∀ (A : Tests.{u,v}) [TopologicalSpace A.Index] (L : Filter A.Index),
    (∀ U ∈ L, ∃ W ∈ L, IsOpen W ∧ W ⊆ U) →
    (∀ f : A.Q, Continuous fun i => A.eval i f) →
    ∀ V : Set A.Index, Dense V → Detects A L V

/-- Existence of a germ and arbitrarily close lifting in general position, for
any choice of representative satisfying the testwise condition. -/
def RegularLiftStatement : Prop :=
  ∀ (A : Tests.{u,v}) (L : Filter A.Index) [FiniteDimensional ℂ (LocalTests A L)],
    (∃ g, IsGerm A L g) ∧
    ∀ (g : Dist A →ₗ[ℂ] Dist A), IsGerm A L g →
      ∀ V, Detects A L V → ∀ U ∈ L, ∀ τ ∈ geometricAt A L,
        ∃ δ ∈ regularSpan A (U ∩ V), g δ = τ

variable {A} {B : Tests.{u,v}}

/-- Near the matching support, every term of the row comes from a nearby
source index. The row may also be empty. -/
def RowsNear (m : Matching A B) (L : Filter A.Index) (L' : Filter B.Index) : Prop :=
  ∀ U ∈ L, ∀ᶠ j in L', ∀ h : j ∈ m.regular, ↑(m.coeff ⟨j, h⟩).support ⊆ U

/-- The transpose takes the local stable dual to the matching local dual and
commutes with the two ordinary germs on all sufficiently close regular combinations. -/
def TransferGermStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (m : Matching A B) (T : A.Q →ₗ[ℂ] B.Q), m.IsTransfer T →
    ∀ (L : Filter A.Index) (L' : Filter B.Index) [FiniteDimensional ℂ (LocalTests A L)],
    RowsNear m L L' → Detects B L' m.regular →
    (geometricAt B L').map T.dualMap ≤ geometricAt A L ∧
    ∀ (g : Dist A →ₗ[ℂ] Dist A) (g' : Dist B →ₗ[ℂ] Dist B),
      IsGerm A L g → IsGerm B L' g' →
        ∃ U ∈ L', ∀ δ ∈ regularSpan B (U ∩ m.regular),
          g (T.dualMap δ) = T.dualMap (g' δ)

/-- Detection and local duality assertions for fixed orbital families. -/
def OrbitalGermStatement : Prop :=
  DenseDetectionStatement.{u,v} ∧ RegularLiftStatement.{u,v} ∧ TransferGermStatement.{u,v}

end Langlands.Endoscopy.Weighted.OrbitalGerm
