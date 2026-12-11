import Langlands.BaseChange.Unitary.SimilitudeChartGroup

/-! # Injectivity of the product Satake transform of the relative similitude groups

See `SimilitudeChartSatakeInjectivity.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

/-- The normalized Satake transform of the product of the base relative similitude groups of a
chart datum is injective on the spherical functions of the product hyperspecial level: a
bi-`K₀`-invariant test function whose transform vanishes at every unramified character of the
product diagonal torus is zero. -/
def ProductSatakeInjectivity {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀]
    [ValuativeRel F₀] [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I] [Nonempty I]
    {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
    [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
    [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ} [NeZero n]
    (D : SimilitudeChartDatum (F₀ := F₀) F n) : Prop :=
  ∀ f : SchwartzBruhat D.P₀, f ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀ →
    (∀ χ : D.UnramifiedProductCharacter, D.satakeTransform₀ f χ.val = 0) → f = 0

end Langlands.BaseChange.Unitary
