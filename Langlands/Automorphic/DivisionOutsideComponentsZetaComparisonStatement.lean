import Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonStatement

/-! # Comparison of the local zeta quotients on `Ω` of summands with the same components off `Ω`

Let `E` be a number field, `A` a central division algebra of dimension `n² = (r + 1)²` over `E`
and `G' = Aˣ` its unit group scheme. For a finite place `w`, the algebra `B_w = E_w ⊗[E] A`
carries its module topology over `E_w` and the Borel σ-algebra of that topology (`placeBorel`).
`IsPlaceAddHaarMeasure w meas` says that `meas` is an additive Haar measure on `B_w`.
`IsMemberZetaPair hG' w ψ n T meas R R'` says that, for some Schwartz–Bruhat function `Φ` on `B_w`
and some coefficient `f` of the submodule `T` of `L²([G'])` at `w` (`memberCoefficients`),
the rational functions `R` and `R'` of `q_w^(-s)` are the rational continuations of the convergent
Godement–Jacquet zeta integrals `Z(Φ, s + (n - 1)/2, f)` and `Z(Φ̂, s + (n - 1)/2, f̌)`, where
`Φ̂` is the Fourier transform of `Φ` for `ψ`, `meas` and the reduced trace, and `f̌(x) = f(x⁻¹)`.

The proposition `DivisionOutsideComponentsZetaComparisonStatement` asserts that, for two summands
`T` and `T₁` with the same components outside the finite set `Ω` of finite places
(`IsOutsideComponentsMember`) and any additive Haar measures `meas w` and `meas₁ w` on `B_w` at the
places `w ∈ Ω`, there are such zeta data for `T` (for `meas w`) and for `T₁` (for `meas₁ w`) at every
`w ∈ Ω`, with nonzero continuations `R_w` and `R₁_w`, such that for all large real `t`
`∏_{w ∈ Ω} R'_w(q_w^(-(1 - t))) / R_w(q_w^(-t)) = c ∏_{w ∈ Ω} R'₁_w(q_w^(-(1 - t))) / R₁_w(q_w^(-t))`
for a nonzero constant `c`.

This is the comparison of global functional equations in the proof of the Lemma of
Deligne–Kazhdan–Vignéras 1984, B.1.e (printed pp. 80–81), written with zeta integrals instead of
gamma factors. For `T`, a global factorizable test function `Φ = ⊗_v Φ_v` and a factorizable
coefficient `f = ⊗_v f_v`, the global functional equation `Z(Φ, s, f) = Z(Φ̂, n - s, f̌)`
(Godement–Jacquet 1972, Theorem 13.8, printed p. 179, for the summands that are not
one-dimensional; Weil, *Basic Number Theory*, Chapter XI, §2, for the one-dimensional ones) holds
with the self-dual additive measures, which normalize the Fourier transforms, and with
multiplicative Haar measures that give `GL_n(𝒪_v)` volume one at almost all finite places
(Godement–Jacquet 1972, proof of Corollary 13.8, printed p. 180). It factors, for a large finite
set `S ⊇ Ω` of places, into an identity
`∏_{v ∈ S} Z_v(Φ̂_v, 1 - s, f̌_v) / Z_v(Φ_v, s, f_v) = L^S(s, T) / L^S(1 - s, T̃)` in the
normalization `s ↦ s + (n - 1)/2` used here. At the places of `S` outside `Ω` the components of `T`
and `T₁` are isomorphic and the same local data serve for both, with local zeta integrals that are
not identically zero (Godement–Jacquet 1972, Theorem 3.3); the partial `L`-functions outside `S`
coincide. Dividing the two identities leaves the products over `Ω`. At `w ∈ Ω`, for a fixed
Fourier transform, replacing the multiplicative measure by the one induced by an additive Haar
measure (`dx / |ν(x)|ⁿ`, as in `HasShiftedSimpleZetaValue`) multiplies both integrals of the
quotient `Z_w(Φ̂_w, 1 - s, f̌_w) / Z_w(Φ_w, s, f_w)` by the same constant, so the quotient does not
change. Replacing the additive measure that defines the Fourier transform by `b` times it, with
`b > 0`, multiplies the quotient by `b`. Replacing the additive character `ψ_w` by
`x ↦ ψ_w(a x)` with `a ∈ E_wˣ` multiplies it by `ω_w(a) |a|^(n s)` times a nonzero constant, where
`ω_w` is the central character of the component at `w`. The central characters of `T` and `T₁`
agree at every place, because they agree outside `Ω` and `Eˣ` is dense in `∏_{w ∈ Ω} E_wˣ`. The
module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
  Langlands.Automorphic.DiscreteHeckeIsolation Langlands.RankinSelberg

section Place

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A]

/-- The Borel σ-algebra of the module topology of `E_w ⊗[E] A` over the completion `E_w` at the
finite place `w`. -/
abbrev placeBorel (w : Langlands.Global.FinitePlace E) :
    MeasurableSpace (FiniteCompletion E w ⊗[E] A) :=
  @borel _ (moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A))

/-- The measure `meas` on `E_w ⊗[E] A` is an additive Haar measure for the module topology over
`E_w` and its Borel σ-algebra. -/
def IsPlaceAddHaarMeasure (w : Langlands.Global.FinitePlace E)
    (meas : @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w)) : Prop :=
  letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
    moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
  letI : MeasurableSpace (FiniteCompletion E w ⊗[E] A) := borel _
  meas.IsAddHaarMeasure

variable (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))

/-- The rational functions `R` and `R'` of `q_w^(-s)` are the continuations of the shifted
Godement–Jacquet zeta integrals `Z(Φ, s + (n - 1)/2, f)` and `Z(Φ̂, s + (n - 1)/2, f̌)` for the
measure `meas` on `E_w ⊗[E] A`, some Schwartz–Bruhat function `Φ` on `E_w ⊗[E] A` (module topology
over `E_w`) and some coefficient `f` of `T` at the finite place `w` (`memberCoefficients`). Here
`Φ̂` is `simpleFourier ψ n meas Φ`, `f̌(x) = f(x⁻¹)` (`Ring.inverse`), and the residue cardinality
and normalized absolute value are those of `E_w` (`CompletionPadic.topologicalData w`). -/
def IsMemberZetaPair (w : Langlands.Global.FinitePlace E)
    (ψ : UnitaryAdditiveCharacter (FiniteCompletion E w)) (n : ℕ)
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    (meas : @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w)) (R R' : RatFunc ℂ) : Prop :=
  letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
    moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
  letI : MeasurableSpace (FiniteCompletion E w ⊗[E] A) := borel _
  ∃ Φ : SchwartzBruhat (FiniteCompletion E w ⊗[E] A), ∃ f ∈ memberCoefficients hG' w T,
    HasShiftedSimpleZetaValue (CompletionPadic.topologicalData w).residueCardinality
      (CompletionPadic.topologicalData w).normalizedAbs n meas
      (Φ : FiniteCompletion E w ⊗[E] A → ℂ) f R ∧
    HasShiftedSimpleZetaValue (CompletionPadic.topologicalData w).residueCardinality
      (CompletionPadic.topologicalData w).normalizedAbs n meas
      (simpleFourier ψ n meas (Φ : FiniteCompletion E w ⊗[E] A → ℂ))
      (fun x => f (Ring.inverse x)) R'

end Place

/-- **The local zeta quotients on `Ω` of two summands with the same components off `Ω` have
proportional products** (the comparison in the proof of the Lemma of Deligne–Kazhdan–Vignéras
1984, B.1.e, from the global functional equation of Godement–Jacquet 1972, Theorem 13.8). Let
`E` be a number field, `r : ℕ`, and `A` a central division algebra over `E` of dimension
`(r + 1)²` whose unit group scheme `G'` is connected reductive. Let `Ω` be a finite set of finite
places, `s p hp` charts `E_p ⊗[E] A ≃ M_{r+1}(E_p)` and `χ p hp` characters of the spherical Hecke
algebra of `GL_{r+1}(E_p)` at the finite places `p ∉ Ω`, `σ` a representation of `G'(E_∞)` on a
complex Hilbert space `H` without closed invariant subspaces other than `0` and `H ≠ 0`, and `ψ w`
a nontrivial unitary additive character of `E_w` for every finite place `w`. Let `T` and `T₁` be
summands with these components outside `Ω` (`IsOutsideComponentsMember`), and let `meas w` and
`meas₁ w` be additive Haar measures on `E_w ⊗[E] A` at the places `w ∈ Ω`. Then there are rational
functions `R w`, `R' w`, `R₁ w`, `R₁' w` and a nonzero constant `c` such that, at every `w ∈ Ω`,
`R w ≠ 0` and `R w`, `R' w` are continued zeta integrals of `T` for `meas w`
(`IsMemberZetaPair`), `R₁ w ≠ 0` and `R₁ w`, `R₁' w` are continued zeta integrals of `T₁` for
`meas₁ w`, and, for all sufficiently large real `t`,
`∏_{w ∈ Ω} R' w (q_w^(-(1 - t))) / R w (q_w^(-t)) = c ∏_{w ∈ Ω} R₁' w (q_w^(-(1 - t))) / R₁ w (q_w^(-t))`,
where `q_w` is the residue cardinality of `E_w`. -/
def DivisionOutsideComponentsZetaComparisonStatement : Prop :=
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
          ∀ (ψ : ∀ w : Langlands.Global.FinitePlace E,
              UnitaryAdditiveCharacter (FiniteCompletion E w))
            (T T₁ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
            (meas meas₁ : ∀ w : Langlands.Global.FinitePlace E,
              @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w)),
            IsOutsideComponentsMember hG' Ω s χ σ T →
            IsOutsideComponentsMember hG' Ω s χ σ T₁ →
            (∀ w ∈ Ω, IsPlaceAddHaarMeasure w (meas w)) →
            (∀ w ∈ Ω, IsPlaceAddHaarMeasure w (meas₁ w)) →
            ∃ (R R' R₁ R₁' : Langlands.Global.FinitePlace E → RatFunc ℂ) (c : ℂ), c ≠ 0 ∧
              (∀ w ∈ Ω, R w ≠ 0 ∧
                IsMemberZetaPair hG' w (ψ w) (r + 1) T (meas w) (R w) (R' w)) ∧
              (∀ w ∈ Ω, R₁ w ≠ 0 ∧
                IsMemberZetaPair hG' w (ψ w) (r + 1) T₁ (meas₁ w) (R₁ w) (R₁' w)) ∧
              ∀ᶠ t : ℝ in Filter.atTop,
                ∏ w ∈ Ω, (R' w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
                      (1 - (t : ℂ))) /
                  (R w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
                c * ∏ w ∈ Ω, (R₁' w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
                      (1 - (t : ℂ))) /
                  (R₁ w).eval (RingHom.id ℂ)
                    (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t)

end Langlands.Automorphic.DivisionHeckeClass
