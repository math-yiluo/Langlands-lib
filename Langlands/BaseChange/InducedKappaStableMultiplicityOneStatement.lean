import Langlands.BaseChange.KappaLift
import Langlands.AllField.Representation.Induction.BlockFactors
import Langlands.Representation.Smooth.IrreducibleCompositionFactors

/-!
# Statement: a `κ`-stable constituent of multiplicity one in a product of `κ`-stable irreducibles

Let `F` be a nonarchimedean local field, `κ` a continuous character of `Fˣ`, `B = (n₁, …, n_r)` a
block shape of `n > 0`, and `π_a` irreducible admissible smooth representations of
`GL_{n_a}(F)`, each carrying a `κ`-intertwiner (`IsKappaIntertwiner`). Then the normalized
product induction `i(π₁, …, π_r)` has an irreducible constituent `ρ₀` of composition
multiplicity one which itself carries a `κ`-intertwiner. By Zelevinsky (1980), Theorem 6.1 and
Proposition 8.4, `ρ₀ = ⟨a₁ + ⋯ + a_r⟩` for `π_a = ⟨a_a⟩` serves. This module states the
proposition and does not prove it. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear SmoothRep.IrreducibleGrothendieckProof

universe u uV

/-- For irreducible admissible smooth representations `π_a` of the blocks `GL_{n_a}(F)` of a
shape `B` of `n > 0`, each with a `κ`-intertwiner, there are an irreducible smooth
representation `ρ₀` of `GL_n(F)` on a space in `Type (max u uV)` with a `κ`-intertwiner `A₀` such
that `ρ₀` has composition multiplicity one in the normalized product induction
`i(π₁, …, π_r)`. -/
def InducedKappaStableMultiplicityOneStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (n : ℕ), 0 < n → ∀ (B : BlockShape n) (κ : Fˣ →* Circle), Continuous κ →
    ∀ (π : ∀ a, SmoothRep.{0, u, uV} ℂ (GeneralLinear (B.size a) F)),
    (∀ a, (π a).IsIrreducible) → (∀ a, (π a).IsAdmissible) →
    (∀ a, ∃ A : Module.End ℂ (π a), IsKappaIntertwiner κ (π a).representation A) →
    ∃ (ρ₀ : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F)) (A₀ : Module.End ℂ ρ₀),
      ρ₀.IsIrreducible ∧ IsKappaIntertwiner κ ρ₀.representation A₀ ∧
      ∀ hfin : (((LocalFieldData.ofInstances F).normalizedProductInductionFunctor B).obj
          π).HasFiniteLength,
        compositionMultiplicity
          ⟨((LocalFieldData.ofInstances F).normalizedProductInductionFunctor B).obj π, hfin⟩
          ρ₀ = 1

end Langlands.BaseChange
