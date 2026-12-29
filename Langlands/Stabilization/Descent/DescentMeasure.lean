import Langlands.Stabilization.Descent.DescentFibre
import Langlands.Stabilization.Descent.DescentProjection
import Langlands.Stabilization.Descent.TamagawaParameterCount
import Langlands.Stabilization.Descent.TamagawaProduct
import Langlands.Stabilization.Descent.TamagawaQuotient
import Langlands.Stabilization.Descent.TamagawaVolume

/-! # The integral image and the first Tamagawa quotient in global descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global DescentDiagram DescentFibre Tamagawa MeasureTheory
open scoped Classical RestrictedProduct

namespace DescentMeasure

variable {F : Type} [Field F] [NumberField F] (V : Finset (Place F))
  {Q₁ Q₂ Q : Type} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q]
  [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
  {I : Outside V → Type} [∀ v, CommGroup (I v)] [∀ v, TopologicalSpace (I v)]
  (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ v, I v) →ₜ* Q)

/-- The two successive cokernels and the local surjections of VII.7.11.
Compatibility is tested at the outside coordinates of an integral adele. -/
def Diagram {J : Place F → Type} [∀ v, CommGroup (J v)] (K : ∀ v, Subgroup (J v))
    {E : Type} [CommGroup E] (g : (Πʳ v, [J v, K v]) →* E) : Prop :=
  ∃ (H : Type) (_ : CommGroup H) (ι : Q →* H) (c : H →* E)
    (r : ∀ v : Outside V, I v →* K (.inr v.val)),
    Function.Surjective ι ∧ ι.ker = q₁.toMonoidHom.range ∧
    Function.Surjective c ∧ c.ker = (ι.comp q₂.toMonoidHom).range ∧
    (∀ v, Function.Surjective (r v)) ∧
    ∀ z : ∀ v, I v, ∀ a : integralSubgroup K V,
      (∀ v : Outside V, a.val (.inr v.val) = (r v (z v)).val) → c (ι (q₃ z)) = g a.val

/-- Exactness and equal fibres of the map from the rational orbit set,
with the total mass formula of VII.7.12(14) on the inverse image of the kernel. -/
def Fibres {A E : Type} [CommGroup A] [CommGroup E] [MeasurableSpace E]
    (L : Subgroup A) (g : A →* E) (ν : Measure E) (Ω : Type) (d : ℕ) (τI τG : ℝ) : Prop :=
  ∃ (A₀ : Type) (_ : CommGroup A₀) (f : A₀ →* A) (π : Ω → L.comap f),
    f.range = g.ker ∧ Function.Surjective π ∧
    (∀ y, Nonempty ({x : Ω // π x = y} ≃ {x : Ω // π x = 1})) ∧
    ν.real Set.univ * τG = τI * Nat.card {x : Ω // f (π x).val = 1} * d

/-- Normalizations on a base cylinder and on one fundamental domain,
together with the cohomological input at the same three maps. -/
def Realization (Ω : Type) (C : Place F → Type) (d : ℕ) (τI τG : ℝ) : Prop :=
  ∃ (J : Place F → Type) (_ : ∀ v, CommGroup (J v)) (_ : ∀ v, Finite (J v))
    (_ : ∀ v, TopologicalSpace (J v)) (_ : ∀ v, DiscreteTopology (J v))
    (_ : ∀ v, MeasurableSpace (J v)) (_ : ∀ v, BorelSpace (J v))
    (K : ∀ v, Subgroup (J v)) (m : ∀ v, Measure (J v)) (_ : ∀ v, (m v).IsHaarMeasure)
    (_ : MeasurableSpace (Πʳ v, [J v, K v])) (_ : BorelSpace (Πʳ v, [J v, K v]))
    (_ : MeasurableMul (Πʳ v, [J v, K v]))
    (μ : Measure (Πʳ v, [J v, K v])) (_ : μ.IsHaarMeasure)
    (E : Type) (_ : CommGroup E) (_ : TopologicalSpace E) (_ : T2Space E)
    (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : MeasurableMul E)
    (ν : Measure E) (_ : ν.IsMulLeftInvariant) (_ : IsFiniteMeasure ν)
    (g : (Πʳ v, [J v, K v]) →* E) (_ : Countable g.ker)
    (D : Set (Πʳ v, [J v, K v])) (W : Finset (Place F)),
    W ⊆ V ∧ (∀ v, m v {1} = (Nat.card (C v) : ENNReal)⁻¹) ∧
    (∀ v ∉ W, m v (K v) = 1) ∧ μ {x | ∀ v, x v ∈ K v} = ∏ v ∈ W, m v (K v) ∧
    Continuous g ∧ MeasurableSet (g.range : Set E) ∧ IsFundamentalDomain g.ker D μ ∧
    Measure.map g (μ.restrict D) = ν.restrict (g.range : Set E) ∧
    Diagram V q₁ q₂ q₃ K g ∧ Fibres (integralSubgroup K V) g ν Ω d τI τG

end DescentMeasure

open DescentMeasure

/-- Passage from the obstruction index to the ratio in VII.7.12. -/
def DescentMeasureStatement : Prop :=
  TamagawaParameterCountStatement.{0,0} → TamagawaProductStatement.{0,0} →
  TamagawaQuotientStatement.{0,0} → TamagawaVolumeStatement.{0,0} →
  ∀ {F : Type} [Field F] [NumberField F] (V : Finset (Place F)),
    (∀ v, (Sum.inl v : Place F) ∈ V) →
    (∀ (J : Place F → Type) [∀ v, CommGroup (J v)] (K : ∀ v, Subgroup (J v)),
      ∃ e : (∀ v : Outside V, K (.inr v.val)) ≃* integralSubgroup K V,
        ∀ x (v : Outside V), (e x).val (.inr v.val) = (x v).val) ∧
    ∀ {Q₁ Q₂ Q : Type} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q]
      [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
      {I : Outside V → Type} [∀ v, CommGroup (I v)] [∀ v, TopologicalSpace (I v)]
      (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : (∀ v, I v) →ₜ* Q),
      (imageGroup q₁ q₂ q₃).FiniteIndex →
      (∀ {J : Place F → Type} [∀ v, CommGroup (J v)] (K : ∀ v, Subgroup (J v))
        {E : Type} [CommGroup E] (g : (Πʳ v, [J v, K v]) →* E),
        Diagram V q₁ q₂ q₃ K g →
        Nonempty ((Q ⧸ imageGroup q₁ q₂ q₃) ≃* (E ⧸ (integralSubgroup K V).map g))) ∧
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (C : Place F → Type)
        [∀ v, Finite (C v)] [∀ v, Nonempty (C v)] (d : ℕ) (τI τG : ℝ),
        τG ≠ 0 → Realization V q₁ q₂ q₃ Ω C d τI τG →
        ((imageGroup q₁ q₂ q₃).index : ℝ) / Nat.card Ω =
          τI / τG * d * ∏ v : V, (Nat.card (C v) : ℝ)

end Langlands.Stabilization.Descent
