import Langlands.Stabilization.Geometric.Localization

/-! Isolating a coordinate of a discrete set of geometric distributions. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric

/-- Finitely many indices lie over parts meeting any bounded set of points. -/
def GeometricTests.DiscreteIndices {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} (T : GeometricTests ζ V) {J : ζ.Part V → Type u}
    (E : Set (Σ p, J p)) : Prop :=
  ∀ X, T.Bounded X → {i ∈ E | ¬ Disjoint X (ζ.locus V i.1)}.Finite

/-- One test separates a chosen basis element from the entire discrete set.
The test can be fixed before the auxiliary set of places is enlarged. -/
def OrbitalSeparationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T),
    D.LocalVariation .orbital → ∀ {J : ζ.Part V → Type u}
      (B : ∀ p, Module.Basis (J p) ℂ (D.U p)) (E : Set (Σ p, J p)),
      T.DiscreteIndices E → ∀ x ∈ E, ∃ f : T.space, ∀ y ∈ E,
        (B y.1 y.2).val f = if y = x then 1 else 0

end Langlands.Stabilization.Geometric
