import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integral image volume and the first Tamagawa ratio -/

namespace Langlands.Stabilization.Descent

open MeasureTheory Set

universe u v

/-- The volume of the image of the integral subgroup and the first
calculation of the parameter-to-orbit ratio, with counting on the kernel. -/
def TamagawaVolumeStatement : Prop :=
  ∀ (F A T : Type u) [CommGroup F] [CommGroup A] [CommGroup T]
    [MeasurableSpace A] [MeasurableSpace T] [MeasurableMul T]
    (f : F →* A) (g : A →* T) (K : Subgroup A)
    (μ : Measure A) (ν : Measure T) [ν.IsMulLeftInvariant] [IsFiniteMeasure ν]
    (U W : Type u) [Finite U] [Nonempty U] [Finite W] [Nonempty W]
    (π : U → K.comap f) (V : Type v) [Fintype V] (C : V → Type u)
    [∀ v, Finite (C v)] [∀ v, Nonempty (C v)]
    (P : Type u) [Finite P] (d : ℕ) (τI τG : ℝ),
    f.range = g.ker →
    (∀ y, Nonempty ({x : U // π x = y} ≃ W)) →
    (K.map g).FiniteIndex → MeasurableSet (K.map g : Set T) →
    Nat.card P = (K.map g).index →
    μ.real (K : Set A) = ∫ t, (Nat.card {a : K // g a.val = t} : ℝ) ∂ν →
    μ.real (K : Set A) * (∏ v, (Nat.card (C v) : ℝ)) = 1 →
    τG ≠ 0 →
    let B := {x : U // f (π x).val = 1}
    ν.real univ * τG = τI * Nat.card B * d →
    Nat.card U = Nat.card (g.comp K.subtype).ker * Nat.card B ∧
    ν.real (K.map g : Set T) * Nat.card U = μ.real (K : Set A) * Nat.card B ∧
    (Nat.card P : ℝ) / Nat.card U = τI / τG * d * ∏ v, (Nat.card (C v) : ℝ)

end Langlands.Stabilization.Descent
