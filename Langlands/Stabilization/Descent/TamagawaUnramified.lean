import Langlands.Cohomology.Profinite.Dimension.Procyclic
import Langlands.Cohomology.Profinite.LongExactSequence
import Mathlib.MeasureTheory.Measure.Basic

/-! # Unramified local cohomology and volume in VII.7.12 -/

noncomputable section

open CategoryTheory MeasureTheory Langlands.ProfiniteCohomology
open scoped ENNReal

namespace Langlands.Stabilization.Descent

universe u v

namespace Tamagawa

variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (A : ShortComplex (Rep.{u} k Γ)) [IsSmoothRep A.X₂] [IsSmoothRep A.X₃]

/-- The map on unramified integral points after taking the quotient by the
image of the simply connected torus on each side. -/
def integralMap (N : Submodule k (cohomology A.X₂ 0)) :=
  let g := (ProfiniteCohomology.map (.id Γ) A.g 0).hom
  N.mapQ (N.map g) g (fun _ hx => Submodule.mem_map_of_mem hx)

/-- Cokernel presentation of the unramified subgroup. -/
abbrev integralCoker (N : Submodule k (cohomology A.X₂ 0)) :=
  let g := (ProfiniteCohomology.map (.id Γ) A.g 0).hom
  ((cohomology A.X₃ 0) ⧸ N.map g) ⧸ (integralMap A N).range

end Tamagawa

open Tamagawa

/-- The component count and unit volume of the integral subgroup, from the
unramified exact sequences and vanishing for connected tori. -/
def TamagawaUnramifiedStatement : Prop :=
  ∀ (k Γ : Type u) [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] (σ : Γ), IsZHatGenerator σ →
    ∀ (A B : ShortComplex (Rep.{u} k Γ))
      [IsSmoothRep A.X₁] [IsSmoothRep A.X₂] [IsSmoothRep A.X₃]
      [IsSmoothRep B.X₁] [IsSmoothRep B.X₂] [IsSmoothRep B.X₃] [Finite B.X₃]
      (hA : A.ShortExact) (_hB : B.ShortExact) (e : A.X₁ ≅ B.X₂)
      [Subsingleton (cohomology A.X₂ 1)] [Subsingleton (cohomology B.X₁ 1)]
      [Subsingleton (cohomology B.X₁ 2)] (N : Submodule k (cohomology A.X₂ 0)),
    (∃ j : integralCoker A N ≃ₗ[k] cohomology B.X₃ 1, ∀ y : cohomology A.X₃ 0,
      j (Submodule.Quotient.mk (Submodule.Quotient.mk y)) =
        (ProfiniteCohomology.map (.id Γ) (e.hom ≫ B.g) 1) (δ hA 0 1 rfl y)) ∧
    Nat.card (integralCoker A N) = Nat.card B.X₃.ρ.invariants ∧
    ∀ (M : Type v) [MeasurableSpace M] [MeasurableSingletonClass M]
      (μ : Measure M) (loc : integralCoker A N → M), Function.Injective loc →
      (∀ x, μ {loc x} = (Nat.card B.X₃.ρ.invariants : ℝ≥0∞)⁻¹) → μ (Set.range loc) = 1

end Langlands.Stabilization.Descent
