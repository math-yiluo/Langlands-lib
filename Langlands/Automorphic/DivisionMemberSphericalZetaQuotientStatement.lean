import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement

/-! # Local zeta quotients of summands of `L²([G'])` at a place with a spherical Hecke character

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme. Let `p` be a finite place of `E` with a chart
`s : E_p ⊗[E] A ≃ M_{r+1}(E_p)` and `χ` a character of the spherical Hecke algebra of
`GL_{r+1}(E_p)`. The proposition `DivisionMemberSphericalZetaQuotientStatement` asserts that for
two irreducible summands `T` and `T₁` of `L²([G'])` which both have spherical Hecke character `χ`
at `p` (`HasSphericalHeckeCharacterOn` for `divisionL2LocalAction hG' p s`), any nontrivial
additive character `ψ` of `E_p` and any additive Haar measure on `E_p ⊗[E] A`, every pair of
continued zeta integrals `R`, `R'` of `T` at `p` with `R ≠ 0` has `R' ≠ 0`, and its quotient
`R'(q_p^(-(1 - t))) / R(q_p^(-t))` agrees for all large real `t` with the quotient of every such
pair of `T₁`.

The components `T_p` and `T₁,p` are irreducible admissible representations of `GL_{r+1}(E_p)` with
nonzero `GL_{r+1}(𝒪_p)`-fixed vectors on which the spherical Hecke algebra acts by `χ`, so they are
isomorphic (Satake). By the local functional equation of Godement–Jacquet 1972, Theorem 3.3 (4)
(printed p. 31), both quotients equal the gamma factor of this component for `ψ` and the Haar
measure. The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
  Langlands.Automorphic.DiscreteHeckeIsolation Langlands.RankinSelberg

/-- **Local zeta quotients at a place with a spherical Hecke character** (Godement–Jacquet 1972,
Theorem 3.3, for isomorphic unramified components). Let `E` be a number field, `r : ℕ`, and `A`
a central division algebra over `E` of dimension `(r + 1)²` whose unit group scheme `G'` is
connected reductive. Let `p` be a finite place, `s : E_p ⊗[E] A ≃ M_{r+1}(E_p)` a chart, `χ` a
character of the spherical Hecke algebra of `GL_{r+1}(E_p)`, `ψ` a nontrivial unitary additive
character of `E_p`, and `meas` an additive Haar measure on `E_p ⊗[E] A`. Let `T` and `T₁` be
irreducible closed invariant subspaces of `L²([G'])` which both have spherical Hecke character
`χ` for `divisionL2LocalAction hG' p s`. If `R ≠ 0`, `R'` are continued zeta integrals of `T` at
`p` and `R₁ ≠ 0`, `R₁'` continued zeta integrals of `T₁` at `p` (`IsMemberZetaPair`, for `ψ`,
`meas` and the degree `r + 1`), then `R' ≠ 0` and, for all sufficiently large real `t`,
`R'(q_p^(-(1 - t))) / R(q_p^(-t)) = R₁'(q_p^(-(1 - t))) / R₁(q_p^(-t))`, where `q_p` is the residue
cardinality of `E_p`. -/
def DivisionMemberSphericalZetaQuotientStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (p : Langlands.Global.FinitePlace E)
        (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
          Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
        (χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ)
        (ψ : UnitaryAdditiveCharacter (FiniteCompletion E p))
        (T T₁ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
        (meas : @Measure (FiniteCompletion E p ⊗[E] A) (placeBorel p))
        (R R' R₁ R₁' : RatFunc ℂ),
        Langlands.Analysis.IsIrreducibleSubrepresentation
          (RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG') T →
        Langlands.Analysis.IsIrreducibleSubrepresentation
          (RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG') T₁ →
        HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p s) T χ →
        HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p s) T₁ χ →
        IsPlaceAddHaarMeasure p meas →
        R ≠ 0 → IsMemberZetaPair hG' p ψ (r + 1) T meas R R' →
        R₁ ≠ 0 → IsMemberZetaPair hG' p ψ (r + 1) T₁ meas R₁ R₁' →
        R' ≠ 0 ∧
          ∀ᶠ t : ℝ in Filter.atTop,
            R'.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData p).residueCardinality
                  (1 - (t : ℂ))) /
              R.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData p).residueCardinality t) =
            R₁'.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData p).residueCardinality
                  (1 - (t : ℂ))) /
              R₁.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData p).residueCardinality t)

end Langlands.Automorphic.DivisionHeckeClass
