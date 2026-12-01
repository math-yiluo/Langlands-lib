# Local gamma factors of the irreducible summands of `L²([G'])`

Module `Langlands.Automorphic.DivisionMemberGammaExistsStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`DivisionMemberGammaExistsStatement`, and contains no proof.

In words: for the unit group `G' = Aˣ` of a central division algebra `A` over a number field `E`,
every irreducible closed invariant subspace `T` of `L²([G'])` has, at every finite place `w` and
for every nontrivial additive character `ψ` of `E_w`, a nonzero local Godement–Jacquet gamma
factor. This is Theorem 3.3 of Godement–Jacquet (1972) for the component `T_w` of `T` at `w`.

## Library notation

`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `L²([G'])`, its right regular
representation `R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`
and `Langlands.Analysis.IsIrreducibleSubrepresentation` are as on the page of
`DivisionOutsideComponentsPlaceLevelStatement`. `UnitaryAdditiveCharacter (FiniteCompletion E w)`
is a continuous unitary additive character of `E_w` different from `1`
(module `Langlands.HarmonicAnalysis.Basic`). `IsMemberGammaFactor hG' w ψ n T gam` is defined in
`Langlands.Automorphic.DivisionMemberGammaFactor`: for some additive Haar measure on
`E_w ⊗[E] A`, the rational function `gam` of `q_w^(-s)` satisfies Godement–Jacquet's local
functional equation for the zeta integrals of the coefficients of `T` at `w`.

## The statement

`DivisionMemberGammaExistsStatement` is the following proposition. Let `E` be a number field,
`r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every nonzero element is a
unit, with `hG'` the connected reductivity of its unit group scheme `G'`. Let `w` be a finite place
of `E`, `ψ` a unitary additive character of `E_w` different from `1`, and `T` a subspace of
`L²([G'])` with `IsIrreducibleSubrepresentation R' T`. Then there is a rational function
`gam : RatFunc ℂ` with `gam ≠ 0` and `IsMemberGammaFactor hG' w ψ (r + 1) T gam`.

## Why the statement is true

1. `[G']` is compact (`divisionAlgebraUnitsCompactQuotient`, module
   `Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof`), so `T` is an irreducible unitary
   representation of `G'(𝔸_E)`. By Getz–Hahn, Theorems 6.6.1, 6.6.2 and 5.7.1 (Flath),
   `T ≅ T_∞ ⊗̂ (⊗'_v T_v)` with `T_w` an irreducible admissible unitary representation of
   `G'(E_w) = (E_w ⊗[E] A)ˣ`. `E_w ⊗[E] A` is a central simple `E_w`-algebra of degree `r + 1`.
2. As explained on the page of `DivisionMemberGammaFactor`, the set `memberCoefficients hG' w T`
   is the space of coefficients of `T_w`, extended by `0` to `E_w ⊗[E] A`.
3. Write `n = r + 1` and `E_w ⊗[E] A ≅ M_m(D)` with `D` a central division algebra of degree `d`
   over `E_w`, so `n = m d`. Since `E_w` has characteristic `0`, `reducedTraceOf n` is the reduced
   trace and `simpleFourier` is the Fourier transform (3.1) of Godement–Jacquet. Their Theorem 3.3
   (printed pp. 30–31), applied to `π = T_w` and the self-dual Haar measure of `E_w ⊗[E] A` for
   `ψ`, gives convergence of `Z(Φ, s + (n − 1)/2, f)` and `Z(Φ̂, s + (n − 1)/2, f̌)` on a right
   half-plane and their rational continuations in `q_w^(-s)`. Part (4) of the theorem, multiplied
   by `L(1 − s, T̃_w)`, gives the functional equation
   `Z(Φ̂, 1 − s + (n − 1)/2, f̌) = γ(s) Z(Φ, s + (n − 1)/2, f)` with
   `γ(s) = (−1)^{m(d−1)} ε(s, T_w, ψ) L(1 − s, T̃_w) / L(s, T_w)`. The sign `(−1)^{m(d−1)}` is
   printed in Theorem 3.3 (4) (printed p. 31); see the page of `DivisionMemberGammaFactor`.
   Here `ε` is a nonzero constant times a power of `q_w^(-s)`, and the `L`-factors are inverses of
   polynomials in `q_w^(-s)` with constant term `1`. So `γ` is a nonzero rational function `gam`
   of `q_w^(-s)`. For every `Φ` and every coefficient `f`, the rational continuations `R` of
   `Z(Φ, s + (n − 1)/2, f)` and `R'` of `Z(Φ̂, s + (n − 1)/2, f̌)` satisfy
   `R'(q_w^(-(1 − s))) = gam(q_w^(-s)) R(q_w^(-s))` as rational functions, and so at every `s`
   where the three are defined. This is `IsMemberGammaFactor hG' w ψ (r + 1) T gam`.

## Comparison with the source

Godement–Jacquet state Theorem 3.3 for an irreducible admissible representation of the units of a
simple algebra over a local field. The statement applies it to the component at `w` of an
irreducible summand of `L²([G'])`, through the coefficients of `T` itself. The gamma factor
`gam` is the multiplier of the zeta integrals, so it includes the sign `(−1)^{m(d−1)}` of
Theorem 3.3 (4). Any additive Haar measure may be used: for `c` times the self-dual measure the
gamma factor is `c` times that for the self-dual one (page of `DivisionMemberGammaFactor`).

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Theorem 3.3, printed pp. 30–31.
* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Theorem 5.7.1 (Flath),
  printed p. 152. Theorems 6.6.1 and 6.6.2, printed pp. 170–171.
