import Langlands.Automorphic.DivisionMemberGammaFactor

/-! # Conductor bounds and fixed vectors for the summands of `L²([G'])` at one place

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme, and let `w` be a finite place at which `E_w ⊗[E] A` is a
division algebra or is isomorphic to `M_n(E_w)`. The proposition
`DivisionMemberGammaLevelStatement` asserts, for every nontrivial additive character `ψ` of
`E_w`, that the orders at `q_w^(-s) = 0` of the local gamma factors at `w` of the irreducible
summands of `L²([G'])` are bounded below, and that a bound `N` above on this order gives one open
subgroup of `G'(E_w)` with a nonzero fixed vector in every summand of order at most `N`.

For an irreducible representation `π` of `GL(1, B)`, `B = E_w ⊗[E] A`, let `a(π)` be the exponent
of `q^(-s)` in `ε(s, π, ψ⁰)` for a character `ψ⁰` trivial on `𝒪_w` and nontrivial on `𝔭_w⁻¹`.
If `ψ(x) = ψ⁰(b x)`, the order of `γ(s, π, ψ) = ε(s, π, ψ) L(1 - s, π̃) / L(s, π)` at
`q^(-s) = 0` is `a(π) + n ord_w(b) + d(π̃)`, where `d(π̃) ≥ 0` is the degree of `L(s, π̃)⁻¹` in
`q^(-s)` (change-of-character formula, Deligne–Kazhdan–Vignéras 1984, B.1.e, printed p. 80).
Since `a(π) ≥ 0`, the order is at least `n ord_w(b)`, and an upper bound on it bounds `a(π)`. A
bounded `a(π)` gives a nonzero vector fixed by a fixed open subgroup: by the lemma of B.1.d of
Deligne–Kazhdan–Vignéras (printed pp. 79–80) when `B` is a division algebra, and by the newform
theorem of Jacquet–Piatetski-Shapiro–Shalika (1981, §5.1) through parabolic induction when
`B ≅ M_n(E_w)`, as in step 6 of `Langlands/Automorphic/DivisionAlgebraHeckeClassFinitenessStatement.md`.
The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis

/-- **Conductor bounds and fixed vectors at a division or split place** (after
Deligne–Kazhdan–Vignéras 1984, B.1.d). Let `E` be a number field, `r : ℕ`, and `A` a central
division algebra over `E` of dimension `(r + 1)²` whose unit group scheme `G'` is connected
reductive. Let `w` be a finite place such that `E_w ⊗[E] A` is a division algebra or is
isomorphic to `M_{r+1}(E_w)`, and `ψ` a nontrivial unitary additive character of `E_w`. Consider
the pairs `(T, gam)` of an irreducible closed invariant subspace `T` of `L²([G'])` and a nonzero
local gamma factor `gam` of `T` at `w` for `ψ` and the degree `r + 1` (`IsMemberGammaFactor`).
Then:

* the orders `orderAtZero gam` of these gamma factors at `q_w^(-s) = 0` are bounded below;
* for every integer `N` there is an open subgroup `U` of `G'(E_w)` such that every `T` of such a
  pair `(T, gam)` with `orderAtZero gam ≤ N` contains a nonzero vector fixed by the right translations
  by the points of `U` (included in `G'(𝔸_E)` at `w`). -/
def DivisionMemberGammaLevelStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (w : Langlands.Global.FinitePlace E),
        ((∀ a : FiniteCompletion E w ⊗[E] A, a ≠ 0 → IsUnit a) ∨
          Nonempty (FiniteCompletion E w ⊗[E] A ≃ₐ[FiniteCompletion E w]
            Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E w))) →
        ∀ ψ : UnitaryAdditiveCharacter (FiniteCompletion E w),
          (∃ c : ℤ, ∀ (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) (gam : RatFunc ℂ),
              Langlands.Analysis.IsIrreducibleSubrepresentation
                (RestrictionSplitCentre.canonicalL2RightAction E
                  (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                  centralSplitTorusCharacter hG') T →
              gam ≠ 0 → IsMemberGammaFactor hG' w ψ (r + 1) T gam →
              c ≤ orderAtZero gam) ∧
          ∀ N : ℤ, ∃ U : Subgroup (PlaceGroupPoints E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w)),
            IsOpen (U : Set (PlaceGroupPoints E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w))) ∧
            ∀ (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
                (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) (gam : RatFunc ℂ),
              Langlands.Analysis.IsIrreducibleSubrepresentation
                (RestrictionSplitCentre.canonicalL2RightAction E
                  (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                  centralSplitTorusCharacter hG') T →
              gam ≠ 0 → IsMemberGammaFactor hG' w ψ (r + 1) T gam → orderAtZero gam ≤ N →
              ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ U,
                RestrictionSplitCentre.canonicalL2RightAction E
                  (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
                  centralSplitTorusCharacter hG'
                  (AdelicGroupPoints.ofPlace E
                    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w) b) x = x

end Langlands.Automorphic.DivisionHeckeClass
