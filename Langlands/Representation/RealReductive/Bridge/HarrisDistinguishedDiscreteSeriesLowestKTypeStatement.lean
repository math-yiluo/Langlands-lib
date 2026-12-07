import Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeStatement
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket

/-! # The discrete-series lowest compact type at the Harris distinguished place -/

noncomputable section

open MeasureTheory Module
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe a h

variable {n : ℕ}

local notation "U" => ↥(HarrisUnitaryGroup n Unit ())
local notation "𝔲" => HarrisUnitaryLieAlgebra n Unit
local notation "𝔨" => harrisUnitaryCompactLie n Unit ()
local notation "E" => harrisRootVector (n := n) (I := Unit) ()

variable (R : HarrisMatrixRealRepresentation.{0,h} n Unit ())

local notation "Vfin" =>
  (Langlands.FiniteVectors.subrepresentation (harrisMatrixCompactAction n Unit () R.action)).toSubmodule

/-- The compact highest weight space for the positive order given by `c` in the
matrix pair of the distinguished factor. -/
def harrisDistinguishedCompactHighestWeightSpace (c : Fin n → ℤ) (wt : Fin n → ℂ) :
    Submodule ℂ Vfin where
  carrier := {x | (∀ a b, c b < c a → E a b ∈ 𝔨 → R.lie (E a b) x = 0) ∧
    ∀ a, R.lie (E a a) x = wt a • x}
  zero_mem' := ⟨fun _ _ _ _ => map_zero _, fun _ => by rw [map_zero, smul_zero]⟩
  add_mem' := fun {x y} hx hy =>
    ⟨fun a b hab hk => by rw [map_add, hx.1 a b hab hk, hy.1 a b hab hk, add_zero],
      fun a => by rw [map_add, hx.2 a, hy.2 a, smul_add]⟩
  smul_mem' := fun r x hx =>
    ⟨fun a b hab hk => by rw [map_smul, hx.1 a b hab hk, smul_zero],
      fun a => by rw [map_smul, hx.2 a, smul_comm]⟩

variable (n) in
/-- Borel–Wallach II.5.2 in the matrix pair at the distinguished place. The
coefficient Lie action has the same scalar infinitesimal character as the
discrete series. One regular grading works for every highest weight vector of
that coefficient in its positive order. -/
def HarrisDistinguishedDiscreteSeriesLowestKTypeStatement : Prop :=
  ∀ (T : HarrisMatrixRealRepresentation.{0,h} n Unit ()) (μ : Measure U),
    μ.IsHaarMeasure → IsHarrisMatrixDiscreteSeries n Unit () T.action μ →
  ∀ {V : Type a} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ξ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V),
    HasCommonInfinitesimalCharacter ξ T.lie →
    ∃ c : Fin n → ℤ, Function.Injective c ∧
      ∀ (v : V) (ν : Fin n → ℂ),
        Kostant.IsProductHighestWeightVectorFor (n := fun _ : Unit => n)
          ξ (fun _ j => (c j : ℝ)) (fun _ => ν) v →
        finrank ℂ (harrisDistinguishedCompactHighestWeightSpace T c
            (fun j => ν j + harrisPositiveNoncompactRootSum () (fun _ => c) () j)) = 1 ∧
        ∀ (wt : Fin n → ℂ)
          (x : (Langlands.FiniteVectors.subrepresentation
            (harrisMatrixCompactAction n Unit () T.action)).toSubmodule), x ≠ 0 →
          x ∈ harrisDistinguishedCompactHighestWeightSpace T c wt →
          ∃ N : Fin n → Fin n → ℕ, (∀ a b, c a ≤ c b → N a b = 0) ∧
            ∀ j, wt j = ν j + harrisPositiveNoncompactRootSum () (fun _ => c) () j +
              ∑ a, ∑ b, (N a b : ℂ) *
                ((if j = a then 1 else 0) - (if j = b then 1 else 0))

end Langlands.RealReductive.Bridge
