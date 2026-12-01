# Conductor bounds and fixed vectors for the summands of `L²([G'])` at one place

Module `Langlands.Automorphic.DivisionMemberGammaLevelStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`DivisionMemberGammaLevelStatement`, and contains no proof.

In words: let `G' = Aˣ` for a central division algebra `A` over a number field `E`, and let `w` be
a finite place at which `E_w ⊗[E] A` is a division algebra or a matrix algebra. Fix a nontrivial
additive character `ψ` of `E_w`. Then the orders at `q_w^(-s) = 0` of the local gamma factors at
`w` of the irreducible summands of `L²([G'])` are bounded below. Moreover, for every bound `N`
there is one open subgroup of `G'(E_w)` that fixes a nonzero vector in every summand whose gamma
factor at `w` has order at most `N`. This is the local content of DKV B.1.d and of the
change-of-character formula of B.1.e, in the form used in the proof of the Corollary of B.1.e.

## Library notation

The notation is that of the pages of `DivisionOutsideComponentsPlaceLevelStatement` and
`DivisionMemberGammaFactor`: `G'`, `L²([G'])`, `R'`, `PlaceGroupPoints E G' (.inr w)` (the group
`G'(E_w)`), `AdelicGroupPoints.ofPlace`, `IsIrreducibleSubrepresentation`,
`UnitaryAdditiveCharacter`, `IsMemberGammaFactor` and `orderAtZero` (the order of a rational
function at `X = 0`).

## The statement

`DivisionMemberGammaLevelStatement` is the following proposition. Let `E` be a number field,
`r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every nonzero element is a
unit, with `hG'` the connected reductivity of its unit group scheme `G'`. Let `w` be a finite place
such that every nonzero element of `E_w ⊗[E] A` is a unit, or `E_w ⊗[E] A ≃ M_{r+1}(E_w)` as
`E_w`-algebras. Let `ψ` be a unitary additive character of `E_w` different from `1`. Call a
*pair* a subspace `T` of `L²([G'])` with `IsIrreducibleSubrepresentation R' T` together with a
rational function `gam ≠ 0` such that `IsMemberGammaFactor hG' w ψ (r + 1) T gam`. Then:

1. there is an integer `c` with `c ≤ orderAtZero gam` for every pair `(T, gam)`;
2. for every integer `N` there is an open subgroup `U` of `G'(E_w)` such that, for every pair
   `(T, gam)` with `orderAtZero gam ≤ N`, some `x ∈ T`, `x ≠ 0`, satisfies
   `R'(ofPlace (.inr w) b) x = x` for all `b ∈ U`.

## Why the statement is true

Write `n = r + 1`, `X = q_w^(-s)`, and `π = T_w` for the component of `T` at `w`. Then `π` is an
irreducible admissible representation of `G'(E_w) = (E_w ⊗[E] A)ˣ`. By the page of
`DivisionMemberGammaFactor`, `gam(X)` is a nonzero constant times
`γ(s, π, ψ) = ε(s, π, ψ) L(1 − s, π̃) / L(s, π)`. The constant is `λ (−1)^{m(d−1)}`, with `λ > 0`
the ratio of the Haar measure to the self-dual one and `(−1)^{m(d−1)}` the sign of
Godement–Jacquet, Theorem 3.3 (4), for `E_w ⊗[E] A ≅ M_m(D)` with `D` of degree `d`. So
`orderAtZero gam` is the order of `γ(s, π, ψ)` at `X = 0`.

1. **The order of `γ`.** Let `ψ⁰` be a character trivial on `𝒪_w` and nontrivial on `𝔭_w⁻¹`, and
   `ψ(x) = ψ⁰(b x)`. Let `a(π)` be the exponent of `X` in `ε(s, π, ψ⁰)`. The change-of-character
   formula (DKV B.1.e, printed p. 80) gives `ε(s, π, ψ) = ω_π(b) |b|^{n(s − 1/2)} ε(s, π, ψ⁰)`.
   Its exponent of `X` is therefore `a(π) + n ord_w(b)`. `1 / L(s, π)` is a polynomial in `X` with
   constant term `1`, and has order `0`. If `L(s, π̃) = 1 / P(X)` with `P(0) = 1` and
   `d(π̃) = deg P ≥ 0`, then `L(1 − s, π̃) = 1 / P(q_w⁻¹ X⁻¹)` has order `d(π̃)`. So
   `orderAtZero gam = a(π) + n ord_w(b) + d(π̃)`.
2. **Lower bound.** At a division place the lemma of DKV B.1.d (printed pp. 79–80) gives
   `a(π) ≥ n − 1 ≥ 0`. At a split place `a(π) ≥ 0`, by step 6 of the page of
   `DivisionAlgebraHeckeClassFinitenessStatement` (newform theory of
   Jacquet–Piatetski-Shapiro–Shalika through parabolic induction). So `c = n ord_w(b)` works; it
   depends on `ψ` only.
3. **Fixed vectors.** If `orderAtZero gam ≤ N`, then `a(π) ≤ N − n ord_w(b) =: k`. At a division
   place, the lemma of DKV B.1.d gives open compact subgroups `K_j` for the integers `j ≥ n − 1`
   (`K_{n−1} = 𝒪_D^×` and `K_j = 1 + 𝔓_D^{j − n + 1}` for `j ≥ n`), and `π` has a nonzero
   `K_j`-fixed vector if and only if `j ≥ a(π)`. Take `U = K_j` with `j = max(n − 1, k)`. If
   `k ≥ n − 1`, then `j = k ≥ a(π)`. If `k < n − 1`, no pair has `orderAtZero gam ≤ N`, since
   `a(π) ≥ n − 1`, and any `U` works. At a split place, step 6 of the same page gives a nonzero
   vector of `π` fixed by the principal congruence subgroup of level `max(1, k)`, transported to
   `G'(E_w)` by an isomorphism `E_w ⊗[E] A ≃ M_n(E_w)`; let `U` be that subgroup. In both cases
   `U` depends on `N` and `ψ` only. Since `T ≅ T_∞ ⊗̂ π ⊗̂ T^{∞,w}`, a pure tensor whose
   `w`-component is a nonzero `U`-fixed vector of `π` is a nonzero vector of `T` fixed by
   `R'(ofPlace (.inr w) b)` for `b ∈ U`.

## Comparison with the sources

DKV state the conductor criterion (B.1.d) for representations of `D^×` and invoke the newform
subgroups for `GL_n`. The change-of-character formula is in B.1.e. The statement combines them
into a lower bound and a fixed open subgroup for every bounded order of the gamma factor. It is
phrased through the summands `T` of `L²([G'])` and their gamma factors (`IsMemberGammaFactor`),
not through the local representation `π`. At a split place the bound on the order holds for all
irreducible admissible representations, as step 6 of the page of
`DivisionAlgebraHeckeClassFinitenessStatement` shows.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.d, printed pp. 79–80: the conductor criterion for the subgroups `K_m` of
  `D^×`. B.1.e, printed p. 80: the change-of-character formula.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Theorem 3.3, printed pp. 30–31: the local factors.
* H. Jacquet, I. I. Piatetski-Shapiro, J. Shalika, *Conducteur des représentations du groupe
  linéaire*, Math. Ann. 256 (1981), 199–214. Registered source `jpss-1981-conductor`. Section
  5.1, printed p. 211: the newform criterion for generic irreducible representations.
* The further local sources at split places (Jacquet's 2012 correction, Casselman 1995,
  Bernstein–Zelevinsky 1977) are those listed on the page of
  `DivisionAlgebraHeckeClassFinitenessStatement`.
