# Comparison of the local zeta quotients on `Ω` of summands with the same components off `Ω`

Module `Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. The module imports only
`Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonStatement`. It defines
`placeBorel`, `IsPlaceAddHaarMeasure` and `IsMemberZetaPair` and states one proposition,
`DivisionOutsideComponentsZetaComparisonStatement`. It contains no proof.

In words: two irreducible summands `T` and `T₁` of `L²([G'])`, for `G' = Aˣ` with `A` a central
division algebra over a number field `E`, that have the same components outside a finite set `Ω`
of finite places, have local zeta integrals at the places of `Ω` whose quotients
`Z(Φ̂, 1 − s, f̌) / Z(Φ, s, f)` have proportional products over `Ω`. Any additive Haar measures
and any nontrivial additive characters may be used at the places of `Ω`. This is the comparison
of global functional equations in the Lemma of Deligne–Kazhdan–Vignéras 1984, B.1.e, written with
zeta integrals instead of gamma factors.

| Declaration | Kind | Source |
| --- | --- | --- |
| `placeBorel` | definition (`abbrev`) | the σ-algebra of `IsMemberGammaFactor` |
| `IsPlaceAddHaarMeasure` | definition | the measures of `IsMemberGammaFactor` |
| `IsMemberZetaPair` | definition | GJ Theorem 3.3 (1)–(2), printed p. 30 |
| `DivisionOutsideComponentsZetaComparisonStatement` | proposition | DKV B.1.e, Lemma and its proof (printed pp. 80–81); GJ Theorem 13.8 and the proof of Corollary 13.8 (printed pp. 179–180); Weil, Chapter XI, §2 |

## Library notation

The notation is that of the pages of `DivisionMemberGammaFactor` and
`DivisionOutsideComponentsGammaComparisonStatement`: `G' = FiniteAlgebraUnits.groupScheme
(Module.finBasis E A)`, `L²([G']) = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')`,
`IsOutsideComponentsMember` (a *member*), `memberCoefficients hG' w T` (the coefficients of the
component of `T` at `w`, viewed on `E_w ⊗[E] A`), `SchwartzBruhat`, `HasShiftedSimpleZetaValue`,
`simpleFourier`, `IsSimpleGammaFactor` and `IsMemberGammaFactor`. `spectralPoint q s = q^(-s)`,
`R.eval (RingHom.id ℂ) x` is the value of the rational function `R` at `x` (Mathlib's
`RatFunc.eval`), and `q_w = (CompletionPadic.topologicalData w).residueCardinality` is the
residue cardinality of `E_w`.

## The definitions

Let `w` be a finite place of `E` and `B_w = E_w ⊗[E] A`.

* `placeBorel w` is the Borel σ-algebra of the module topology of `B_w` over `E_w`. These are
  the topology and σ-algebra that `IsMemberGammaFactor` puts on `B_w`, so a measure
  `@Measure B_w (placeBorel w)` is a measure of the kind over which `IsMemberGammaFactor`
  quantifies.
* `IsPlaceAddHaarMeasure w meas` says that `meas` is an additive Haar measure on `B_w` for this
  topology and σ-algebra (`Measure.IsAddHaarMeasure`).
* `IsMemberZetaPair hG' w ψ n T meas R R'` says that there are a Schwartz–Bruhat function `Φ` on
  `B_w` (module topology over `E_w`) and a coefficient `f ∈ memberCoefficients hG' w T` such that
  `HasShiftedSimpleZetaValue q_w |·|_w n meas Φ f R` and
  `HasShiftedSimpleZetaValue q_w |·|_w n meas Φ̂ f̌ R'`, where `|·|_w` is the normalized absolute
  value `(CompletionPadic.topologicalData w).normalizedAbs`, `Φ̂ = simpleFourier ψ n meas Φ` and
  `f̌(x) = f(Ring.inverse x)`. So `R` and `R'` are the rational continuations in `q_w^(-s)` of the
  convergent zeta integrals `Z(Φ, s + (n − 1)/2, f)` and `Z(Φ̂, s + (n − 1)/2, f̌)` for `meas`.

`IsSimpleGammaFactor` quantifies over exactly the data that `IsMemberZetaPair` asserts to exist.
So if `gam` satisfies `IsMemberGammaFactor hG' w ψ n T gam` with the Haar measure `meas`, then
`GammaFunctionalEquation q_w 1 0 gam R R'` holds for every pair `R`, `R'` with
`IsMemberZetaPair hG' w ψ n T meas R R'`.

## The statement

`DivisionOutsideComponentsZetaComparisonStatement` is the following proposition. Let `E` be a
number field, `r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every
nonzero element is a unit, with `hG'` the connected reductivity of its unit group scheme `G'`.
Let `Ω`, the charts `s`, the spherical Hecke characters `χ` and the representation `σ` of
`G'(E_∞)` on `H` with `IsIrreducibleSubrepresentation σ ⊤` be as in
`DivisionOutsideComponentsGammaComparisonStatement`, and let `ψ w` be a nontrivial unitary
additive character of `E_w` for every finite place `w`. Let `T` and `T₁` be members
(`IsOutsideComponentsMember hG' Ω s χ σ`), and let `meas w` and `meas₁ w` be measures on `B_w`,
for all finite places `w`, that are additive Haar measures at the places `w ∈ Ω`
(`IsPlaceAddHaarMeasure`). Then there are rational functions `R w`, `R' w`, `R₁ w`, `R₁' w` and a
complex number `c ≠ 0` such that

1. for every `w ∈ Ω`, `R w ≠ 0` and `IsMemberZetaPair hG' w (ψ w) (r + 1) T (meas w) (R w) (R' w)`;
2. for every `w ∈ Ω`, `R₁ w ≠ 0` and
   `IsMemberZetaPair hG' w (ψ w) (r + 1) T₁ (meas₁ w) (R₁ w) (R₁' w)`;
3. for all sufficiently large real `t`,

   `∏_{w ∈ Ω} R' w (q_w^(-(1 − t))) / R w (q_w^(-t)) = c · ∏_{w ∈ Ω} R₁' w (q_w^(-(1 − t))) / R₁ w (q_w^(-t))`.

The values of `meas w` and `meas₁ w` at the places outside `Ω` play no role. Each `ψ w` is
continuous and different from `1` (the fields `continuous_toFun` and `nontrivial` of
`UnitaryAdditiveCharacter`).

```lean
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
```

## Why the statement is true

Write `n = r + 1`, `T_v` for the component of a member `T` at a place `v`, and use the
normalization `s ↦ s + (n − 1)/2` of `HasShiftedSimpleZetaValue`, in which the local zeta
integrals of `T_w` are multiples of `L(s, T_w)` (Godement–Jacquet, Theorem 3.3 (2)).

1. **Components.** At a finite place `p ∉ Ω` the components of `T` and `T₁` are unramified with
   the same spherical Hecke character `χ p hp`, and at infinity both are equivalent to `σ`. So
   `T_v ≅ T₁,v` at every place `v ∉ Ω`. Their central characters are Hecke characters of
   `𝔸_Eˣ / Eˣ` that agree at every place outside `Ω`. Their quotient is therefore trivial on the
   image of `Eˣ` in `∏_{w ∈ Ω} E_wˣ`, which is dense, so the central characters agree at the places
   of `Ω` as well.
2. **Global functional equation.** Fix a nontrivial character `ψ⁰ = ⊗_v ψ⁰_v` of `𝔸_E / E`, the
   self-dual additive measures `dx_v` for `ψ⁰_v ∘ τ`, which normalize the Fourier transforms, and
   multiplicative Haar measures `d^×x_v` on `B_vˣ` such that `GL_n(𝒪_v)` has volume one at almost
   all finite places `v` (Godement–Jacquet, proof of Corollary 13.8, printed p. 180). The local
   zeta integrals in steps 2–4 are taken with these measures. For a factorizable Schwartz–Bruhat
   function `Φ = ⊗_v Φ_v` on `A_𝔸` and a factorizable coefficient `f = ∏_v f_v` of `T`, the
   global zeta integral `Z(Φ, s, f)` converges for `Re s > n`, is the product of the local ones,
   and satisfies `Z(Φ, s, f) = Z(Φ̂, n − s, f̌)`. For the members that are not one-dimensional this is
   Godement–Jacquet, Theorem 13.8 (printed p. 179). For a one-dimensional member, a unitary
   character `f` of `D_𝔸ˣ` trivial on `Dˣ`, it follows from Weil's Poisson summation argument for
   the zeta function of a division algebra (Weil, Chapter XI, §2, printed pp. 204–206) with the
   character `f` inserted. The page of `DivisionOutsideComponentsGammaComparisonStatement` gives
   this argument in its section "The functional equation for one-dimensional members".
3. **Partial quotient.** Let `S ⊇ Ω` be a finite set of places containing the archimedean places
   and the places where `A` or `ψ⁰` ramify. At a finite `v ∉ S` take `Φ_v` the characteristic
   function of a maximal order, which is its own Fourier transform, and `f_v` the normalized
   spherical coefficient of `T_v`. With the multiplicative measure for which `GL_n(𝒪_v)` has volume
   one, the shifted local integrals are `L(s, T_v)` and `L(1 − s, T̃_v)` (Godement–Jacquet, proof
   of Corollary 13.8, printed p. 180). With the multiplicative measure `dx_v / |ν(x)|_v^n` induced
   by the self-dual additive measure they would only be constant multiples of these factors; for
   `n = 1` the constant is `1 − q_v⁻¹`. Dividing the global equation by these factors gives
   `∏_{v ∈ S} Z_v(Φ̂_v, 1 − s, f̌_v) / Z_v(Φ_v, s, f_v) = L^S(s, T) / L^S(1 − s, T̃)`
   (shifted normalization), provided the local integrals at the places of `S` are not identically
   zero. Godement–Jacquet's Theorem 3.3 (3) (and its archimedean analogue) gives finitely many
   data whose normalized integrals `Z(Φ, s + (n − 1)/2, f) / L(s, T_v)` add up to a nonzero
   constant, so one of these integrals is not identically zero.
4. **Cancellation outside `Ω`.** Make the same choices for `T₁`, with the same `S`. At the places
   of `S ∖ Ω` the components are isomorphic, so the same `Φ_v` and the same coefficient serve for
   both members and the local quotients agree. The partial `L`-functions outside `S` agree as well.
   Dividing the two identities leaves `∏_{w ∈ Ω} Q_w(s) = ∏_{w ∈ Ω} Q₁,w(s)`, where `Q_w` and
   `Q₁,w` are the local quotients at `w` for `ψ⁰_w`, the self-dual additive measure in the Fourier
   transform and the multiplicative measure `d^×x_w` of step 2.
5. **Other measures and characters.** In `HasShiftedSimpleZetaValue` and `simpleFourier` the one
   measure `meas w` serves both as the additive measure of the Fourier transform and, through
   `d^×x = d meas(x) / |ν(x)|ⁿ`, as the multiplicative measure, and the Fourier transform uses the
   character `ψ w`. Pass from the data of step 4 to these in three moves.
   * Keep the Fourier transform `Φ̂_w` fixed and replace `d^×x_w` by `d meas(x) / |ν(x)|ⁿ`, which is
     `κ_w d^×x_w` for some constant `κ_w > 0`. Both `Z_w(Φ_w, s, f_w)` and
     `Z_w(Φ̂_w, 1 − s, f̌_w)` are multiplied by `κ_w`, so the quotient does not change.
   * Replace the self-dual measure in the Fourier transform by `meas w = b_w dx_w`, with
     `b_w > 0`. This multiplies `Φ̂_w`, hence `Z_w(Φ̂_w, 1 − s, f̌_w)` and the quotient, by `b_w`.
   * Write `ψ w (y) = ψ⁰_w(a_w y)` with `a_w ∈ E_wˣ`. Replacing `ψ⁰_w` by `ψ w` turns `Φ̂_w(y)`
     into `Φ̂_w(a_w y)`, and substituting `y ↦ a_w⁻¹ y` multiplies the dual integral, hence the
     quotient, by `ω_w(a_w) |a_w|_w^{ns}` times a nonzero constant, where `ω_w` is the central
     character at `w`.

   The same moves for `T₁` and `meas₁ w` multiply its quotient by `ω₁,w(a_w) |a_w|_w^{ns}` times a
   nonzero constant. By step 1, `ω₁,w = ω_w`, so the factor `ω_w(a_w) |a_w|_w^{ns}` is the same
   for `T` and `T₁`. So for arbitrary Haar measures `meas w`, `meas₁ w` and the characters `ψ w`,
   the two products of local quotients over `Ω` agree up to a nonzero constant `c`.
6. **Rational continuations and real points.** By Godement–Jacquet, Theorem 3.3 (2), the local
   integrals at `w` have rational continuations `R w`, `R' w` in `q_w^(-s)`, so the data of
   step 4, with the measures of step 5, satisfy `IsMemberZetaPair`. By step 3, `R w ≠ 0` and
   `R₁ w ≠ 0`. The identity of step 5 is an identity of meromorphic functions of `s`. Each of the
   nonzero polynomials involved (the denominators of `R w`, `R' w`, `R₁ w`, `R₁' w` and the
   numerators of the divisors `R w`, `R₁ w`) has finitely many roots, and for `q_w > 1` the maps
   `t ↦ q_w^(-t)` and `t ↦ q_w^(-(1 − t))` are injective on the real line. So for all large real
   `t` every evaluation is regular and every divisor is nonzero, and `RatFunc.eval` gives the
   values of these functions at `s = t`.

## How the statement is used

A proof of this proposition yields the gamma-factor comparison
`DivisionOutsideComponentsGammaComparisonStatement` by choosing the Haar measures in the
`IsMemberGammaFactor` witnesses and applying their local functional equations at sufficiently
large real parameters.

## Comparison with the sources

* DKV's Lemma (B.1.e, printed p. 80) concludes that the `L`- and `ε`-factors of two automorphic
  representations agree on `S`. Its proof (printed p. 81) divides the two global functional
  equations. The proposition keeps only the outcome of the division, step 4 above, expressed
  through local zeta integrals, up to a constant.
* The proposition does not mention gamma factors. The local functional equation in
  `IsMemberGammaFactor` identifies the local quotient with its gamma factor wherever the
  evaluations are regular and the divisor is nonzero.
* The Haar measures and the additive characters at the places of `Ω` are arbitrary, and the two
  members may use different measures. For these reasons the products agree only up to the
  constant `c`.
* Real `t` replaces complex `s` because the proposition evaluates rational functions with
  `RatFunc.eval`, which is meaningful away from the roots of the denominators.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`
  (printed page = PDF page − 4). B.1.e, printed p. 80: the global functional equation and the
  Lemma. Printed p. 81: the proof of the Lemma.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras` (printed
  page = PDF page − 10). Theorem 3.3, printed pp. 30–31: convergence, the `L`-factor, a finite
  sum of normalized integrals equal to a nonzero constant (3), and the local functional equation.
  Theorem 13.8, printed p. 179: the global functional equation `Z(Φ, s, f) = Z(Φ̂, n − s, f̌)`.
  Proof of Corollary 13.8, printed p. 180: the multiplicative Haar measures with `K_v` of volume
  one and the unramified data at the places outside `S`.
* A. Weil, *Basic Number Theory*, second edition, Grundlehren der mathematischen
  Wissenschaften 144, Springer, 1973. Registered source `weil-1973-basic-number-theory` (printed
  page = PDF page − 17). Chapter XI, §2, printed pp. 203–206: the zeta function of a simple
  algebra over an A-field and its functional equation by Poisson summation.
