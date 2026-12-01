import Langlands.Automorphic.DivisionMemberGammaFactor

/-! # Conductor bounds and fixed vectors for the summands of `L²([G'])` at a split place

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme, and let `w` be a finite place at which `E_w ⊗[E] A` is
isomorphic to `M_n(E_w)`, so that `G'(E_w) ≅ GL_n(E_w)`. The proposition
`DivisionMemberGammaSplitLevelStatement` asserts, for every nontrivial additive character `ψ` of
`E_w`, that the orders at `q_w^(-s) = 0` of the local gamma factors at `w` of the irreducible
summands of `L²([G'])` are bounded below, and that a bound `N` above on this order gives one open
subgroup of `G'(E_w)` with a nonzero fixed vector in every summand of order at most `N`.

This is the case of `DivisionMemberGammaLevelStatement` at the places where `E_w ⊗[E] A` splits.
For an irreducible representation `π` of `GL_n(E_w)` the order of
`γ(s, π, ψ) = ε(s, π, ψ) L(1 - s, π̃) / L(s, π)` at `q^(-s) = 0` is `a(π) + n ord_w(b) + d(π̃)`,
with `ψ(x) = ψ⁰(b x)` for a character `ψ⁰` of conductor `𝒪_w`, `a(π)` the conductor exponent and
`d(π̃) ≥ 0` the degree of `L(s, π̃)⁻¹` (Deligne–Kazhdan–Vignéras 1984, B.1.e, printed p. 80).
The newform theorem of Jacquet–Piatetski-Shapiro–Shalika (1981, §5.1), applied through parabolic
induction from supercuspidal representations, gives `a(π) ≥ 0` and a nonzero vector fixed by the
principal congruence subgroup of level `max(1, a(π))`. The module states the proposition and
contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis

/-- **Conductor bounds and fixed vectors at a split place** (after
Deligne–Kazhdan–Vignéras 1984, B.1.d–e, and Jacquet–Piatetski-Shapiro–Shalika 1981, §5.1). Let
`E` be a number field, `r : ℕ`, and `A` a central division algebra over `E` of dimension
`(r + 1)²` whose unit group scheme `G'` is connected reductive. Let `w` be a finite place such
that `E_w ⊗[E] A` is isomorphic to `M_{r+1}(E_w)`, and `ψ` a nontrivial unitary additive character
of `E_w`. Consider the pairs `(T, gam)` of an irreducible closed invariant subspace `T` of
`L²([G'])` and a nonzero local gamma factor `gam` of `T` at `w` for `ψ` and the degree `r + 1`
(`IsMemberGammaFactor`). Then:

* the orders `orderAtZero gam` of these gamma factors at `q_w^(-s) = 0` are bounded below;
* for every integer `N` there is an open subgroup `U` of `G'(E_w)` such that every `T` of such a
  pair `(T, gam)` with `orderAtZero gam ≤ N` contains a nonzero vector fixed by the right
  translations by the points of `U` (included in `G'(𝔸_E)` at `w`). -/
def DivisionMemberGammaSplitLevelStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (w : Langlands.Global.FinitePlace E),
        Nonempty (FiniteCompletion E w ⊗[E] A ≃ₐ[FiniteCompletion E w]
          Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E w)) →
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
