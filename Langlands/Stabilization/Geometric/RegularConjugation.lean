import Langlands.Stabilization.Geometric.LeviSliceRegular

/-! # Invariant linear forms on smooth height components -/

noncomputable section
open Langlands.Global
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric
open GeometricTests

/-- The span of all smooth component tests with the given central character
and compact support modulo the central torus. -/
def GeometricTests.regularSpan {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : Z.Character}
    (T : GeometricTests ζ V) (j : G.Indices V) : Submodule ℂ (Z.domain V j → ℂ) :=
  Submodule.span ℂ {b | T.RegularPart j b}

/-- Inner conjugation differences of smooth component tests. The span
is formed inside all functions to allow comparison with restrictions. -/
def GeometricTests.innerDifferences {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : Z.Character}
    (T : GeometricTests ζ V) (j : G.Indices V) : Submodule ℂ (Z.domain V j → ℂ) :=
  Submodule.span ℂ {b | ∃ (a : Z.domain V j → ℂ) (y : Z.domain V j),
    T.RegularPart j a ∧ b = (fun x => a (y⁻¹ * x * y)) - a}

/-- The value depends only on the component restriction modulo all smooth
inner conjugation differences there. -/
def GeometricTests.RespectsInner {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : Z.Character}
    (T : GeometricTests ζ V) (j : G.Indices V) (d : T.space →ₗ[ℂ] ℂ) : Prop :=
  ∀ f : T.space, (fun x => f.val ⟨j,x⟩) ∈ T.innerDifferences j → d f = 0

/-- The smooth component tests form a conjugation-stable subspace.
A form on tests admits an invariant linear extension along restriction
precisely when it kills all relations from inner differences. -/
def RegularConjugationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)} {ζ : Z.Character} (T : GeometricTests ζ V) (j : G.Indices V),
    let S := T.regularSpan j
    (∀ b, b ∈ S ↔ T.RegularPart j b) ∧
    (∀ (y : Z.domain V j) (b : S), (fun x => b.val (y⁻¹ * x * y)) ∈ S) ∧
    (∀ f : T.space, SmoothOnDomain Z V f.val → CompactSupportMod Z V f.val →
      (fun x => f.val ⟨j,x⟩) ∈ S) ∧
    ((∀ f : T.space, SmoothOnDomain Z V f.val ∧ CompactSupportMod Z V f.val) →
      ∀ d : T.space →ₗ[ℂ] ℂ, T.RespectsInner j d ↔ ∃ l : S →ₗ[ℂ] ℂ,
        (∀ (y : Z.domain V j) (b : S), ∃ b' : S,
          (∀ x, b'.val x = b.val (y⁻¹ * x * y)) ∧ l b' = l b) ∧
        ∀ (f : T.space) (b : S), (∀ x, b.val x = f.val ⟨j,x⟩) → l b = d f)

end Langlands.Stabilization.Geometric
