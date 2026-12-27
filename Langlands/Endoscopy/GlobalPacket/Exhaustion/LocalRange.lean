import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAction
import Langlands.Representation.Archimedean.SmoothVectors

/-! # Range conditions for local Hecke operators -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical InnerProductSpace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

/-- The space of vectors fixed by a subgroup. -/
def LocalAction.fixed {G : Type} [Group G] [TopologicalSpace G]
    (R : LocalAction.{w} G) (K : Subgroup G) : Submodule ℂ R.H where
  carrier := {y | ∀ k ∈ K, R.ρ k y = y}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy k hk => by rw [map_add, hx k hk, hy k hk]
  smul_mem' := fun c _ hx k hk => by rw [map_smul, hx k hk]

/-- Left invariance gives fixed image, the normalized subgroup average
projects onto the distinguished line when this is the fixed space, and a
finite coefficient bound on left translates gives a common finite-dimensional
image for compact-admissible actions. -/
def LocalRangeStatement : Prop :=
  LocalActionStatement.{w} →
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (R : LocalAction.{w} G) (m : Measure G) [m.IsHaarMeasure] (K : Subgroup G),
    (∀ f, Integrable f m → (∀ k ∈ K, ∀ x, f (k * x) = f x) →
      ∀ y, R.act m f y ∈ R.fixed K) ∧
    (MeasurableSet (K : Set G) → m K = 1 →
      let e : G → ℂ := fun x => if x ∈ K then 1 else 0
      Integrable e m ∧ (R.fixed K = ⊥ → R.act m e = 0) ∧
      (R.fixed K = Submodule.span ℂ {R.unit} →
        ∀ y, R.act m e y = ⟪R.unit, y⟫_ℂ • R.unit)) ∧
    (IsCompact (K : Set G) → Langlands.Archimedean.IsAdmissible R.ρ K →
      ∀ V : Submodule ℂ (K → ℂ), FiniteDimensional ℂ V →
      ∃ U : Submodule ℂ R.H, FiniteDimensional ℂ U ∧
        ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        (∀ x, (fun k : K => f (k.val⁻¹ * x)) ∈ V) → ∀ y, R.act m f y ∈ U)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
