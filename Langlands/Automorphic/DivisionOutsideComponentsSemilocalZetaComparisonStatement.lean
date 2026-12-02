import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement

/-! # Comparison of local zeta quotients over a finite set of places `S ⊇ Ω`

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme. Fix a finite set `Ω` of finite places, charts
`E_p ⊗[E] A ≃ M_{r+1}(E_p)` and characters `χ_p` of the spherical Hecke algebras at the finite
places `p ∉ Ω`, and an irreducible representation `σ` of `G'(E_∞)` on a Hilbert space. Let `T` and
`T₁` be irreducible summands of `L²([G'])` with these components outside `Ω`
(`IsOutsideComponentsMember`).

The proposition `DivisionOutsideComponentsSemilocalZetaComparisonStatement` asserts that there
are a finite set `S ⊇ Ω` of finite places, nontrivial additive characters `ψ_w` and additive Haar
measures `meas w` on `E_w ⊗[E] A` at the places `w ∈ S`, the same for `T` and `T₁`, and continued
zeta integrals `R w ≠ 0`, `R' w` of `T` and `R₁ w ≠ 0`, `R₁' w` of `T₁` at every `w ∈ S`
(`IsMemberZetaPair`), such that for all large real `t`
`∏_{w ∈ S} R'_w(q_w^(-(1 - t))) / R_w(q_w^(-t)) = c ∏_{w ∈ S} R'₁_w(q_w^(-(1 - t))) / R₁_w(q_w^(-t))`
for a nonzero constant `c`.

This is the global part of the proof of the Lemma of Deligne–Kazhdan–Vignéras 1984, B.1.e
(printed pp. 80–81): the global functional equation `Z(Φ, s, f) = Z(Φ̂, n - s, f̌)` of
Godement–Jacquet 1972, Theorem 13.8 (printed p. 179), for the summands that are not
one-dimensional, and of Weil, *Basic Number Theory*, Chapter XI, §2, for the one-dimensional
ones, factored over the places as in the proof of Corollary 13.8 (printed p. 180) for a
nontrivial character `ψ⁰` of `𝔸_E / E` with local components `ψ_w`, and divided for `T` and `T₁`.
The places outside `S` and the archimedean places contribute the same factors for `T` and `T₁`.
The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
  Langlands.Automorphic.DiscreteHeckeIsolation Langlands.RankinSelberg

/-- **The local zeta quotients of two summands with the same components off `Ω` have
proportional products over some finite set `S ⊇ Ω`** (the division of the global functional
equations of Godement–Jacquet 1972, Theorem 13.8, in the proof of the Lemma of
Deligne–Kazhdan–Vignéras 1984, B.1.e). Let `E` be a number field, `r : ℕ`, and `A` a central
division algebra over `E` of dimension `(r + 1)²` whose unit group scheme `G'` is connected
reductive. Let `Ω` be a finite set of finite places, `s p hp` charts `E_p ⊗[E] A ≃ M_{r+1}(E_p)`
and `χ p hp` characters of the spherical Hecke algebra of `GL_{r+1}(E_p)` at the finite places
`p ∉ Ω`, and `σ` a representation of `G'(E_∞)` on a complex Hilbert space `H` without closed
invariant subspaces other than `0` and `H ≠ 0`. Let `T` and `T₁` be summands with these
components outside `Ω` (`IsOutsideComponentsMember`). Then there are a finite set `S ⊇ Ω` of
finite places, unitary additive characters `ψ w` different from `1`, measures `meas w` which are
additive Haar measures on `E_w ⊗[E] A` at the places `w ∈ S`, rational functions `R w`, `R' w`,
`R₁ w`, `R₁' w` and a nonzero constant `c` such that, at every `w ∈ S`, `R w ≠ 0` and `R w`,
`R' w` are continued zeta integrals of `T` for `ψ w` and `meas w` (`IsMemberZetaPair`),
`R₁ w ≠ 0` and `R₁ w`, `R₁' w` are continued zeta integrals of `T₁` for `ψ w` and `meas w`, and,
for all sufficiently large real `t`,
`∏_{w ∈ S} R' w (q_w^(-(1 - t))) / R w (q_w^(-t)) = c ∏_{w ∈ S} R₁' w (q_w^(-(1 - t))) / R₁ w (q_w^(-t))`,
where `q_w` is the residue cardinality of `E_w`. -/
def DivisionOutsideComponentsSemilocalZetaComparisonStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A],
      Algebra.IsCentral E A → Module.finrank E A = (r + 1) ^ 2 →
      (∀ a : A, a ≠ 0 → IsUnit a) →
      ∀ (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
        (Ω : Finset (Langlands.Global.FinitePlace E))
        (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
            (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
              Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
          (χ : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
            (Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ))
          (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (σ : Representation ℂ (InfiniteAdelicGroupPoints E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))) H),
          Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤ →
          ∀ (T T₁ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))),
            IsOutsideComponentsMember hG' Ω s χ σ T →
            IsOutsideComponentsMember hG' Ω s χ σ T₁ →
            ∃ S : Finset (Langlands.Global.FinitePlace E), Ω ⊆ S ∧
            ∃ (ψ : ∀ w : Langlands.Global.FinitePlace E,
                UnitaryAdditiveCharacter (FiniteCompletion E w))
              (meas : ∀ w : Langlands.Global.FinitePlace E,
                @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w))
              (R R' R₁ R₁' : Langlands.Global.FinitePlace E → RatFunc ℂ) (c : ℂ), c ≠ 0 ∧
              (∀ w ∈ S, IsPlaceAddHaarMeasure w (meas w)) ∧
              (∀ w ∈ S, R w ≠ 0 ∧
                IsMemberZetaPair hG' w (ψ w) (r + 1) T (meas w) (R w) (R' w)) ∧
              (∀ w ∈ S, R₁ w ≠ 0 ∧
                IsMemberZetaPair hG' w (ψ w) (r + 1) T₁ (meas w) (R₁ w) (R₁' w)) ∧
              ∀ᶠ t : ℝ in Filter.atTop,
                ∏ w ∈ S, (R' w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
                      (1 - (t : ℂ))) /
                  (R w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
                c * ∏ w ∈ S, (R₁' w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
                      (1 - (t : ℂ))) /
                  (R₁ w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t)

end Langlands.Automorphic.DivisionHeckeClass
