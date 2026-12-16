import Langlands.AlgebraicGeometry.CurveNormalization
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.KrullDimension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic

/-!
# Simultaneous normalization of families of curves

Ngô, Definition 5.1.1. The ambient hypotheses on `y` and the conditions
on a map `ξ` to the family are separate predicates.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

/-- A projective flat family with reduced one-dimensional fibres. -/
def IsReducedCurveFamily {Y S : Scheme.{u}} (y : Y ⟶ S) : Prop :=
  StacksIsProjective y ∧ Flat y ∧
    ∀ s : S, IsReduced (y.fiber s) ∧ topologicalKrullDim (y.fiber s) = 1

/-- A simultaneous normalization of `y` in the sense of Ngô 5.1.1.
There is a single open in `Y` meeting every fibre densely. -/
def IsSimultaneousNormalization {Y Z S : Scheme.{u}} (y : Y ⟶ S) (ξ : Z ⟶ Y) : Prop :=
  IsProper ξ ∧ IsBirational ξ ∧ IsProper (ξ ≫ y) ∧ Smooth (ξ ≫ y) ∧
    ∃ U : Y.Opens, IsIso (ξ ∣_ U) ∧ ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y))

/-- The induced morphism of the two families after the same base change. -/
noncomputable def normalizationBaseChange {Y Z S T : Scheme.{u}}
    (y : Y ⟶ S) (ξ : Z ⟶ Y) (t : T ⟶ S) : pullback (ξ ≫ y) t ⟶ pullback y t :=
  pullback.map _ _ _ _ ξ (𝟙 T) (𝟙 S) (by simp) (by simp)

/-- Finiteness, compatibility with arbitrary change of base and identification
of the geometric fibres with individual normalizations. -/
def SimultaneousNormalizationFibersStatement : Prop :=
  ∀ (S Y Z : Scheme.{u}) (y : Y ⟶ S) (ξ : Z ⟶ Y),
    IsReducedCurveFamily y → IsSimultaneousNormalization y ξ →
    IsFinite ξ ∧
    (∀ (T : Scheme.{u}) (t : T ⟶ S),
      IsSimultaneousNormalization (pullback.snd y t) (normalizationBaseChange y ξ t)) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S),
      IsCurveNormalization (normalizationBaseChange y ξ s))

end Langlands.AlgebraicGeometry
