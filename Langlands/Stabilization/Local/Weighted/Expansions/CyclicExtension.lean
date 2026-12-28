import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Langlands.Representation.Smooth.Schur.Statement
import Mathlib.GroupTheory.OrderOfElement

/-! # Extension of a twisted action through the cyclic quotient -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- A scalar as an invertible endomorphism of the representation space. -/
def scalarUnit (V : Type v) [AddCommGroup V] [Module ℂ V] : ℂˣ →* (Module.End ℂ V)ˣ :=
  Units.map (algebraMap ℂ (Module.End ℂ V)).toMonoidHom

/-- The order of the twisting coset modulo the image of the centre. -/
def TwistExtension.period {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D] {θ : G ≃* G}
    (A : TwistExtension θ H D) : ℕ :=
  orderOf (QuotientGroup.mk' ((Subgroup.center H).map A.q) (A.q A.t))

/-- MW III.2.4, extension to the ambient group in a base point chart.
`U` is the value at the base point. The normalization `c` is chosen once. -/
def CyclicExtensionStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SigmaCompactSpace G] [SigmaCompactSpace H]
    {θ : G ≃* G} (A : TwistExtension θ H D), A.Untwists → 0 < A.period →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
    IsAdmissible π → π.IsIrreducible →
    ∀ (U : (Module.End ℂ V)ˣ), (∀ g, U * π.asGroupHom g = π.asGroupHom (θ g) * U) →
    ∀ (χ : Subgroup.center H →* ℂˣ), IsLocallyConstant (χ : Subgroup.center H → ℂˣ) →
    (∀ (z : Subgroup.center H) (g : G), z.val = A.i g → scalarUnit V (χ z) = π.asGroupHom g) →
    ∃ (c : ℂˣ) (ρ : Representation ℂ H V),
      IsAdmissible ρ ∧ ρ.IsIrreducible ∧ ρ.comp A.i = π ∧
      (∀ g, ρ.asGroupHom (A.j g) = scalarUnit V c⁻¹ * (π.asGroupHom g * U)) ∧
      (∀ (z : Subgroup.center H) (g : G) (n : ℤ),
        ρ.asGroupHom (z.val * A.i g * A.t ^ n) =
          scalarUnit V (χ z) * π.asGroupHom g * (scalarUnit V c⁻¹ * U) ^ n) ∧
      ∀ (z : Subgroup.center H) (g : G), A.t ^ A.period = z.val * A.i g →
        U ^ A.period = scalarUnit V (c ^ A.period * χ z) * π.asGroupHom g

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CyclicExtensionStatement
