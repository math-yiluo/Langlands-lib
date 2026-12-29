import Langlands.Stabilization.Global.SupplementaryTraces

/-! # Translated correlations in the ordinary adelic Hecke space -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
open Langlands.GroupScheme Langlands.Global

namespace Langlands.Stabilization.Global

/-- The scalar function corresponding to the operator product
`T(f) π(g) T(f)†` for a unitary representation with inversion-invariant Haar measure. -/
def HaarData.correlation {H : Type} [Group H] [TopologicalSpace H]
    (M : HaarData H) (f : H → ℂ) (g x : H) : ℂ := by
  let := M.measurable
  exact ∫ a, f a * conj (f (x⁻¹ * a * g)) ∂M.vol

/-- The translated correlation belongs to the ordinary Hecke space. -/
def HeckeCorrelationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (M : HaarData (AdelicGroupPoints F G)),
    IsConnectedReductive G → D.X = ⊥ → (∀ x, D.θ x = x) →
    ∀ (f : AdelicGroupPoints F G → ℂ), f ∈ D.space →
      ∀ g, M.correlation f g ∈ D.space

end Langlands.Stabilization.Global
