import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement

/-! # Local zeta integrals of summands of `L²([G'])` under a change of additive character

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme, `w` a finite place of `E` and `ψ`, `ψ'` nontrivial unitary
additive characters of `E_w`. The proposition `DivisionMemberZetaCharacterChangeStatement`
asserts that there is a nonzero rational function `M` (depending only on `w`, `ψ` and `ψ'`) such
that, for every irreducible summand `T` of `L²([G'])`, every additive Haar measure on
`E_w ⊗[E] A` and every pair `R`, `R'` of continued zeta integrals of `T` at `w` for `ψ`
(`IsMemberZetaPair`), the pair `R`, `λ M R'` is a pair of continued zeta integrals of `T` at `w`
for `ψ'`, for some constant `λ ≠ 0`.

Write `ψ'(x) = ψ(a x)` with `a ∈ E_wˣ`. Then the Fourier transform of `Φ` for `ψ'` is
`y ↦ Φ̂(a y)`. The substitution `y ↦ a⁻¹ y` in the dual zeta integral, the module `|a|^(n²)` of
`y ↦ a y` on `E_w ⊗[E] A`, `|ν(a⁻¹ y)| = |a|⁻ⁿ |ν(y)|` and the central character `ω` of the
component `T_w` give `Z(Φ̂ ∘ a, s, f̌) = ω(a) |a|^(-n s) Z(Φ̂, s, f̌)`. In the shifted
normalization this is `M = X^(-n ord(a))` and `λ = ω(a) |a|^(-n(n - 1)/2)`. It is the zeta-integral
form of the change-of-character relation `ε(s, π_w, ψ_w^b) = ω_w(b) |b|^(n(s - 1/2)) ε(s, π_w, ψ_w)`
of Deligne–Kazhdan–Vignéras 1984, B.1.e (printed p. 80), with the Haar measure kept fixed. The
module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis

/-- **Change of additive character in the local zeta integrals of a summand** (the zeta-integral
form of the change-of-character relation of Deligne–Kazhdan–Vignéras 1984, B.1.e, printed p. 80).
Let `E` be a number field, `r : ℕ`, and `A` a central division algebra over `E` of dimension
`(r + 1)²` whose unit group scheme `G'` is connected reductive. Let `w` be a finite place and `ψ`,
`ψ'` nontrivial unitary additive characters of `E_w`. Then there is a nonzero rational function
`M` such that for every irreducible closed invariant subspace `T` of `L²([G'])`, every additive
Haar measure `meas` on `E_w ⊗[E] A` and all rational functions `R`, `R'` with
`IsMemberZetaPair hG' w ψ (r + 1) T meas R R'`, there is `λ ≠ 0` with
`IsMemberZetaPair hG' w ψ' (r + 1) T meas R (C λ * M * R')`. -/
def DivisionMemberZetaCharacterChangeStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (w : Langlands.Global.FinitePlace E)
        (ψ ψ' : UnitaryAdditiveCharacter (FiniteCompletion E w)),
        ∃ M : RatFunc ℂ, M ≠ 0 ∧
          ∀ T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))),
            Langlands.Analysis.IsIrreducibleSubrepresentation
              (RestrictionSplitCentre.canonicalL2RightAction E
                (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                centralSplitTorusCharacter hG') T →
            ∀ meas : @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w),
              IsPlaceAddHaarMeasure w meas →
              ∀ R R' : RatFunc ℂ, IsMemberZetaPair hG' w ψ (r + 1) T meas R R' →
                ∃ c : ℂ, c ≠ 0 ∧
                  IsMemberZetaPair hG' w ψ' (r + 1) T meas R (RatFunc.C c * M * R')

end Langlands.Automorphic.DivisionHeckeClass
