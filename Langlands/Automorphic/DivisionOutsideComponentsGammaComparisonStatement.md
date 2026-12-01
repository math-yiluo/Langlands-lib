# Comparison of the gamma factors on `Ω` of summands with the same components off `Ω`

Module `Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It defines the predicate
`IsOutsideComponentsMember` and states one proposition,
`DivisionOutsideComponentsGammaComparisonStatement`. It contains no proof.

In words: let `G' = Aˣ` for a central division algebra `A` over a number field `E`, and let `Ω` be
a finite set of finite places. Take two irreducible summands `T` and `T₁` of `L²([G'])` that have
the same prescribed unramified components at the finite places outside `Ω` and the same
archimedean component. Then the products over `w ∈ Ω` of their local gamma factors agree up to a
nonzero constant. This is the comparison of global functional equations in the Lemma of
Deligne–Kazhdan–Vignéras 1984, B.1.e, for the group `GL(1, A)`.

| Declaration | Kind | Source |
| --- | --- | --- |
| `IsOutsideComponentsMember` | definition | the hypotheses of `DivisionOutsideComponentsPlaceLevelStatement` |
| `DivisionOutsideComponentsGammaComparisonStatement` | proposition | DKV B.1.e, Lemma (printed p. 80); GJ Corollary 13.8 (printed p. 179); Weil, Chapters VII §5 and XI §2 |

## Library notation

The notation is that of the pages of `DivisionOutsideComponentsPlaceLevelStatement` and
`DivisionMemberGammaFactor`:
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `L²([G'])`, its right regular
representation `R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`,
`Langlands.Analysis.IsIrreducibleSubrepresentation`, the local actions
`divisionL2LocalAction hG' p (s p hp)` of `GL_{r+1}(E_p)` on `L²([G'])` through a chart
`s p hp : E_p ⊗[E] A ≃ M_{r+1}(E_p)`, `HasSphericalHeckeCharacterOn`, the inclusion
`AdelicGroupPoints.ofInfinite E G'` of `G'(E_∞)` in `G'(𝔸_E)`, `UnitaryAdditiveCharacter`,
`IsMemberGammaFactor` and `orderAtZero`. `spectralPoint q s = q^(-s)`
(`Langlands.RankinSelberg.spectralPoint`, module
`Langlands.Representation.RankinSelberg.RationalContinuation`), and `R.eval (RingHom.id ℂ) x` is
the value of the rational function `R` at `x` (Mathlib's `RatFunc.eval`: the quotient of the
values of its numerator and denominator). `q_w` is the residue cardinality
`(CompletionPadic.topologicalData w).residueCardinality` of `E_w`.

## The definition

`IsOutsideComponentsMember hG' Ω s χ σ T`, for a closed subspace `T` of `L²([G'])`, is the
conjunction of the three hypotheses on `T` in `DivisionOutsideComponentsPlaceLevelStatement`:

1. `IsIrreducibleSubrepresentation R' T`;
2. for every finite place `p ∉ Ω`, `T` has the spherical Hecke character `χ p hp` for
   `divisionL2LocalAction hG' p (s p hp)` (`HasSphericalHeckeCharacterOn`);
3. some linear isometry `f : H → L²([G'])` has values in `T` and satisfies
   `f (σ g x) = R'(ofInfinite g) (f x)` for all `g ∈ G'(E_∞)` and `x ∈ H`.

Such a `T` is called a *member*. The definition only names the hypotheses, so that the theorem
`divisionOutsideComponentsPlaceLevel_of_gamma` can state the comparison through it.

## The statement

`DivisionOutsideComponentsGammaComparisonStatement` is the following proposition. Let `E` be a
number field, `r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every
nonzero element is a unit, with `hG'` the connected reductivity of its unit group scheme `G'`.
Let `Ω` be a finite set of finite places, `s` and `χ` charts and Hecke characters at the finite
places outside `Ω` as above, and `σ` a representation of `G'(E_∞)` on a complex Hilbert space
`H` with `IsIrreducibleSubrepresentation σ ⊤`. Let `ψ w` be a unitary additive character of
`E_w` different from `1`, for every finite place `w`. Let `T` and `T₁` be members, and let
`gam w`, `gam₁ w` be rational functions such that, for every `w ∈ Ω`, `gam w ≠ 0`,
`IsMemberGammaFactor hG' w (ψ w) (r + 1) T (gam w)`, `gam₁ w ≠ 0` and
`IsMemberGammaFactor hG' w (ψ w) (r + 1) T₁ (gam₁ w)`. Then there is a complex number `c ≠ 0`
such that, for all sufficiently large real `t`,

`∏_{w ∈ Ω} gam w (q_w^(-t)) = c · ∏_{w ∈ Ω} gam₁ w (q_w^(-t))`.

## Why the statement is true

Write `n = r + 1` and `T_v` for the component of a member `T` at a place `v`. For a finite place
`w`, write `E_w ⊗[E] A ≅ M_{m_w}(D_w)` with `D_w` a central division algebra of degree `d_w`, and
for a nontrivial additive character `ψ_w` of `E_w` let

`γ(s, T_w, ψ_w) = ε(s, T_w, ψ_w) L(1 − s, T̃_w) / L(s, T_w)`

be the quotient of the factors of Godement–Jacquet, Theorem 3.3. By the page of
`DivisionMemberGammaFactor`, a gamma factor `gam` of `T` at `w` for `ψ_w` is
`gam(q_w^(-s)) = λ (−1)^{m_w(d_w−1)} γ(s, T_w, ψ_w)`, where `(−1)^{m_w(d_w−1)}` is the sign printed
in Theorem 3.3 (4) and `λ > 0` is the ratio of the Haar measure to the self-dual one. Fix a
nontrivial character `ψ⁰ = ⊗_v ψ⁰_v` of `𝔸_E / E`.

1. **Components.** By steps 1 and 2 of the page of `DivisionOutsideComponentsPlaceLevelStatement`,
   a member `T` is a restricted tensor product `T_∞ ⊗̂ (⊗'_p T_p)` of irreducible
   representations. Two members `T` and `T₁` have isomorphic components at every place outside
   `Ω`: at a finite `p ∉ Ω` both are unramified with Hecke character `χ p hp`, and at infinity
   both are equivalent to `σ`.
2. **Global functional equation.** For every member `T`,
   `L(s, T) = a_T ε(s, T) L(1 − s, T̃)` as meromorphic functions, where `L(s, T) = ∏_v L(s, T_v)`
   and `ε(s, T) = ∏_v ε(s, T_v, ψ⁰_v)` run over all places and `a_T` is a nonzero constant.
   If `T` is not one-dimensional, its automorphic forms lie in Godement–Jacquet's cuspidal space
   (step 4 of the same page), and this is their Corollary 13.8 (printed p. 179), with `a_T = 1`.
   If `T` is one-dimensional, the global zeta integrals of `T` satisfy the functional equation
   `Z(Φ, s, f) = Z(Φ̂, n − s, f̌)` of Godement–Jacquet's Theorem 13.8, as shown in the next
   section. The derivation of Corollary 13.8 from Theorem 13.8 (printed pp. 179–182) uses only
   this equation for factorizable `Φ = ⊗_v Φ_v` and coefficients `f = ∏_v f_v`, the absolute
   convergence of the global integral for `Re s > n`, and the local theory at every place. At
   each place `v` it chooses local data whose zeta integrals add up to `L(s, T_v)` and whose dual
   integrals add up to `a_v ε(s, T_v, ψ⁰_v) L(1 − s, T̃_v)`, with constants `a_v ≠ 0` that are
   `1` for almost all `v` (printed p. 180). Applied to `T` it gives the equation with
   `a_T = ∏_v a_v`.
3. **Partial quotient.** Let `S` be a finite set of places containing the archimedean places,
   `Ω`, and the places where `A`, `T`, `T₁` or `ψ⁰` ramify. For `v ∉ S`, `a_v = 1` and
   `ε(s, T_v, ψ⁰_v) = 1`: on printed p. 180 the local datum at such `v` is the characteristic
   function of `M_n(𝒪_v)`, which is its own Fourier transform, with the spherical coefficients of
   `T_v` and `T̃_v`, whose zeta integrals are `L(s, T_v)` and `L(1 − s, T̃_v)`. Dividing the
   equation of step 2 by the `L`-factors outside `S` gives

   `∏_{v ∈ S} ε(s, T_v, ψ⁰_v) L(1 − s, T̃_v) / L(s, T_v) = a_T⁻¹ L^S(s, T) / L^S(1 − s, T̃)`,

   where `L^S` is the product over the places outside `S`. The same identity holds for `T₁`.
4. **Cancellation outside `Ω`.** By step 1, `L^S(s, T) = L^S(s, T₁)`,
   `L^S(1 − s, T̃) = L^S(1 − s, T̃₁)`, and the factors at `v ∈ S ∖ Ω` agree for `T` and `T₁`.
   These are nonzero meromorphic functions, so
   `∏_{w ∈ Ω} γ(s, T_w, ψ⁰_w) = (a_{T₁} / a_T) ∏_{w ∈ Ω} γ(s, T₁,w, ψ⁰_w)`. This is the
   comparison in the proof of the Lemma of DKV B.1.e (printed pp. 80–81), up to the constant.
5. **Other characters, signs and measures.** For `w ∈ Ω` there is `b_w ∈ E_wˣ` with
   `ψ w (y) = ψ⁰_w(b_w y)`. The `L`-factors do not depend on the additive character, and the
   change-of-character formula of DKV B.1.e (printed p. 80) gives
   `ε(s, π, ψ w) = ω_π(b_w) |b_w|^{n(s − 1/2)} ε(s, π, ψ⁰_w)`, with `ω_π` the central character.
   So `γ(s, T_w, ψ w)` and `γ(s, T₁,w, ψ w)` arise from the factors of step 4 by the same factor
   `|b_w|^{n(s − 1/2)}` and the nonzero constants `ω_{T_w}(b_w)` and `ω_{T₁,w}(b_w)`. The sign
   `(−1)^{m_w(d_w−1)}` depends only on `E_w ⊗[E] A`, so it is the same for `T` and `T₁`. The
   Haar measures in `IsMemberGammaFactor` for `T` and for `T₁` contribute positive constants.
   Hence `∏_{w ∈ Ω} gam w (q_w^(-s)) = c ∏_{w ∈ Ω} gam₁ w (q_w^(-s))` as meromorphic functions
   of `s`, for a constant `c ≠ 0`.
6. **Real points.** The denominator of each `gam w` and `gam₁ w` has finitely many nonzero
   roots. For large real `t`, `q_w^(-t)` is nonzero and smaller in absolute value than all of
   them, so `RatFunc.eval` gives the values of the meromorphic functions of step 5 at `s = t`.

## The functional equation for one-dimensional members

Let `T = ℂ φ` be a one-dimensional member. Then `R'(g) φ = f(g) φ` for a continuous unitary
character `f` of `G'(𝔸_E) = D_𝔸ˣ`, where `D = A` and `D_𝔸 = 𝔸_E ⊗[E] A`. The function `φ / f` is
invariant under all right translations, so `φ` is a constant multiple of `f` almost everywhere.
Since `φ` is left `Dˣ`-invariant, `f` is trivial on `Dˣ`. The global coefficients of `T` are the
multiples of `f`, and `f̌ = f⁻¹`. Write `ω_s(z) = |ν(z)|^s` for the reduced norm `ν`. With `Φ̂` the Fourier
transform on `D_𝔸` for `ψ⁰ ∘ τ` and the self-dual (Tamagawa) measure, the claim is

`Z(Φ, s, f) = ∫_{D_𝔸ˣ} Φ(z) f(z) ω_s(z) dμ(z) = Z(Φ̂, n − s, f⁻¹)`

as meromorphic functions of `s`, for every Schwartz–Bruhat function `Φ` on `D_𝔸`. For `f = 1`
this is Weil, *Basic Number Theory*, Chapter XI, §2 (proof of Proposition 2, printed
pp. 204–206), which follows the proof of Theorem 2 of Chapter VII, §5 (printed pp. 121–124), the
functional equation of Tate's zeta integrals for an arbitrary quasi-character. The same steps
apply to `f`, with the following changes.

* **Convergence.** Since `|f| = 1`, the integrals are majorized by Weil's integrals for `f = 1`.
  So `Z(Φ, s, f)` converges absolutely for `Re s > n`, and the cut-off integral
  `Z₀(Φ, s, f) = ∫ Φ(z) f(z) ω_s(z) F₀(ω₁(z)) dμ(z)`, with Weil's function `F₀` that vanishes
  near `0`, converges for all `s` and is entire.
* **Folding and Poisson summation.** `f`, `ω_s` and `F₁(ω₁(z))` are invariant under right
  multiplication by `Dˣ` (`ω_s` is trivial on `Dˣ` by the product formula). Let
  `X = D_𝔸ˣ / Dˣ` be the space of the cosets `z Dˣ`, with the invariant measure `μ̇` for which
  `∫_{D_𝔸ˣ} F dμ = ∫_X ∑_{ξ ∈ Dˣ} F(z ξ) dμ̇(ż)` for integrable `F` (Weil, Chapter II, §4,
  formula (6), printed p. 36). Since `D` is a division algebra, `Dˣ = D ∖ {0}`, so for
  `Re s > n` the integral `Z₁(Φ, s, f)` with the cut-off `F₁ = 1 − F₀` is
  `∫_X (∑_{ξ ∈ Dˣ} Φ(z ξ)) f(z) ω_s(z) F₁(ω₁(z)) dμ̇(ż)`. Poisson summation on `D_𝔸` with respect
  to the lattice `D`, applied to `x ↦ Φ(z x)`, whose Fourier transform is
  `y ↦ ω_n(z)⁻¹ Φ̂(y z⁻¹)` since `x ↦ z x` has module `ω_n(z)`, gives for `z ∈ D_𝔸ˣ`
  `Φ(0) + ∑_{ξ ∈ Dˣ} Φ(z ξ) = ω_n(z)⁻¹ (Φ̂(0) + ∑_{η ∈ Dˣ} Φ̂(η z⁻¹))`.
* **Inversion.** The cut-off dual integral
  `Z₀(Φ̂, n − s, f⁻¹) = ∫_{D_𝔸ˣ} Φ̂(z) f(z)⁻¹ ω_{n−s}(z) F₀(ω₁(z)) dμ(z)` converges for all `s`.
  Take `F₀(t) = F₁(t⁻¹)`. The inversion `z ↦ z⁻¹` of the unimodular group `D_𝔸ˣ` preserves `μ`
  (as in Weil, printed p. 123), so before any folding this integral equals
  `∫_{D_𝔸ˣ} Φ̂(z⁻¹) f(z) ω_{s−n}(z) F₁(ω₁(z)) dμ(z)`: the inverse character of the dual side
  returns to `f`. Folding this integral by formula (6) gives the periodization
  `∑_{ξ ∈ Dˣ} Φ̂(ξ⁻¹ z⁻¹) = ∑_{η ∈ Dˣ} Φ̂(η z⁻¹)`, the sum on the right-hand side of the Poisson
  formula. Hence, for `Re s > n`,
  `Z₁(Φ, s, f) − Z₀(Φ̂, n − s, f⁻¹) = ∫_X (Φ̂(0) − ω_n(z) Φ(0)) f(z) ω_{s−n}(z) F₁(ω₁(z)) dμ̇(ż)`.
* **The zero term.** `Dˣ` is not a normal subgroup of the norm-one group
  `D_𝔸¹ = ker ω₁` when `n > 1`, so `D_𝔸¹ / Dˣ` is a homogeneous space, not a group; it is compact
  (Weil, Chapter XI, §2, printed p. 205). Let `M` be the group of the elements
  `(u, …, u)` with `u > 0` of the archimedean part `E_∞ ⊆ 𝔸_E`, which is central in `D_𝔸ˣ`;
  `ω₁` maps it isomorphically onto `ℝ_{>0}`, since `ω₁(u, …, u) = u^{n [E : ℚ]}`. Then
  `D_𝔸ˣ = M × D_𝔸¹` as groups, and `Dˣ ⊆ D_𝔸¹` by the product formula, so the central norm
  splitting identifies `X` with `M × (D_𝔸¹ / Dˣ)` through `(m, z¹ Dˣ) ↦ m z¹ Dˣ`. Every Haar
  measure of `D_𝔸ˣ` has the form `μ = dm × μ¹` with `dm` corresponding to `dt / t` on `ℝ_{>0}`
  and `μ¹` a Haar measure on `D_𝔸¹`. Formula (6) for `Dˣ ⊆ D_𝔸¹` shows that `μ̇` corresponds to `dm × μ̇¹`, where `μ̇¹` is
  the `D_𝔸¹`-invariant measure on `D_𝔸¹ / Dˣ` induced by `μ¹`. The unitary character `f`
  restricted to `M` is `ω_{iτ}` for some real `τ`, and `f(m z¹) = ω_{iτ}(m) f(z¹)`. The rest of
  the integrand depends only on `ω₁(m)`. So the zero term is the product of
  `δ = ∫_{D_𝔸¹ / Dˣ} f dμ̇¹`, where `f` restricted to `D_𝔸¹` is a function on `D_𝔸¹ / Dˣ` because
  it is trivial on `Dˣ`, and of `∫_{ℝ_{>0}} (Φ̂(0) − t^n Φ(0)) t^{s + iτ − n} F₁(t) dt / t`. For
  `h ∈ D_𝔸¹`, left translation by `h` preserves `μ̇¹` and multiplies `f` by `f(h)`, so
  `(1 − f(h)) δ = 0`. Hence `δ = 0` if `f` is nontrivial on `D_𝔸¹`, and `δ` is the volume
  `μ̇¹(D_𝔸¹ / Dˣ) > 0` otherwise. With the function `λ(s) = ∫_{ℝ_{>0}} t^s F₁(t) dt / t` of
  Lemma 6 of Chapter VII, §5 (printed p. 121), the zero term is
  `δ (Φ̂(0) λ(s + iτ − n) − Φ(0) λ(s + iτ))`.

So `Z(Φ, s, f) = Z₀(Φ, s, f) + Z₀(Φ̂, n − s, f⁻¹) + δ (Φ̂(0) λ(s + iτ − n) − Φ(0) λ(s + iτ))`.
Replacing `(Φ, s, f)` by `(Φ̂, n − s, f⁻¹)` replaces `τ` by `−τ` and `Φ̂` by `Φ(−·)`, and keeps
`δ`, which is real. Since
`−1 ∈ Dˣ` is central, `f(−z) = f(z)`, so the first two terms are exchanged. By
`λ(−s) = −λ(s)` (Lemma 6) the last term is unchanged. This is the claimed equation.

## Comparison with the sources

* DKV's Lemma (B.1.e, printed p. 80) concludes that the `L`- and `ε`-factors on `S` of two
  automorphic representations agree, using the algebraic independence of the functions
  `s ↦ q^(-s)` for powers `q` of distinct primes. The statement keeps only the weaker comparison
  of the products of the gamma factors, up to a constant, along large real `s`. The proof of
  DKV's Corollary (printed p. 81) takes the exponents of the equal `ε`-factors; the module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelReduction` runs the same order
  argument with the orders of the gamma factors instead.
* The local characters `ψ w` are arbitrary and need not be the components of a character of
  `𝔸_E / E`, and the Haar measures in `IsMemberGammaFactor` are arbitrary. The gamma factors
  also carry the sign of Godement–Jacquet, Theorem 3.3 (4), and the global equation of a
  one-dimensional member is only used up to the constant `a_T`. For these reasons the products
  agree only up to the constant `c`.
* The statement covers all members, the one-dimensional ones included. Godement–Jacquet's
  Theorem and Corollary 13.8 concern the cuspidal space only. For the one-dimensional members
  the global equation comes from Weil's Poisson summation argument with the character `f`
  inserted, as above.
* Real `t` replaces complex `s` because the proposition evaluates rational functions with
  `RatFunc.eval`, which is meaningful away from the roots of the denominators.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.e, printed p. 80: the global functional equation, the change-of-character
  formula and the Lemma. Printed p. 81: the Corollary.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Theorem 3.3, printed pp. 30–31: the local factors and the sign in (4). Theorem 13.8
  and Corollary 13.8, printed p. 179: the global functional equation for the cuspidal space.
  Printed pp. 179–182: the derivation of Corollary 13.8 from Theorem 13.8.
* A. Weil, *Basic Number Theory*, second edition, Grundlehren der mathematischen
  Wissenschaften 144, Springer, 1973. Registered source `weil-1973-basic-number-theory`,
  SHA-256 `32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b` (printed page =
  PDF page − 17). Chapter II, §4, printed p. 36: formula (6), integration over the quotient of
  a locally compact group by a discrete subgroup. Chapter VII, §5, printed pp. 120–124: Lemma 6
  and Theorem 2, the functional equation of the zeta integrals of an A-field for an arbitrary
  quasi-character. Chapter XI, §2, printed pp. 203–206: the zeta function of a simple algebra
  over an A-field, the compactness of `D_𝔸¹ / Dˣ` (p. 205) and the functional equation by Poisson
  summation.
* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Theorem 5.7.1 (Flath),
  printed p. 152. Theorems 6.6.1 and 6.6.2, printed pp. 170–171. Proposition 7.1.2, printed
  p. 184.
