import Langlands.Automorphic.DivisionMemberGammaFactor

/-! # Local gamma factors of the irreducible summands of `L²([G'])`

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme. The proposition `DivisionMemberGammaExistsStatement` asserts
that every irreducible closed invariant subspace `T` of `L²([G'])` has, at every finite place `w`
and for every nontrivial additive character `ψ` of `E_w`, a nonzero local Godement–Jacquet gamma
factor (`IsMemberGammaFactor`).

This is Theorem 3.3 of Godement–Jacquet 1972 (printed pp. 30–31) for the component `T_w` of
`T ≅ T_∞ ⊗̂ (⊗'_v T_v)` at `w`. The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis

/-- **Local gamma factors of the summands of `L²([G'])`** (after Godement–Jacquet 1972,
Theorem 3.3). Let `E` be a number field, `r : ℕ`, and `A` a central division algebra over `E` of
dimension `(r + 1)²` whose unit group scheme `G'` is connected reductive. Let `T` be a closed
`G'(𝔸_E)`-invariant subspace of `L²([G'])` (canonical measure, right regular representation)
without closed invariant subspaces other than `0` and `T`. Then for every finite place `w` of `E`
and every nontrivial unitary additive character `ψ` of `E_w`, there is a nonzero rational
function `gam` of `q_w^(-s)` which is a local gamma factor of `T` at `w` for `ψ` and the degree
`r + 1` (`IsMemberGammaFactor`): it satisfies the local functional equation of the zeta
integrals of the coefficients of `T` at `w`. -/
def DivisionMemberGammaExistsStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (w : Langlands.Global.FinitePlace E)
        (ψ : UnitaryAdditiveCharacter (FiniteCompletion E w))
        (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))),
        Langlands.Analysis.IsIrreducibleSubrepresentation
          (RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG') T →
        ∃ gam : RatFunc ℂ, gam ≠ 0 ∧ IsMemberGammaFactor hG' w ψ (r + 1) T gam

end Langlands.Automorphic.DivisionHeckeClass
