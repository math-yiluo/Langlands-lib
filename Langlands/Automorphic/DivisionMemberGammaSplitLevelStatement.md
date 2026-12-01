# Conductor bounds and fixed vectors for the summands of `L²([G'])` at a split place

Module `Langlands.Automorphic.DivisionMemberGammaSplitLevelStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`DivisionMemberGammaSplitLevelStatement`, and contains no proof.

In words: let `G' = Aˣ` for a central division algebra `A` of dimension `n² = (r + 1)²` over a
number field `E`, and let `w` be a finite place at which `E_w ⊗[E] A` is isomorphic to
`M_n(E_w)`, so that `G'(E_w) ≅ GL_n(E_w)`. Fix a nontrivial additive character `ψ` of `E_w`. Then
the orders at `q_w^(-s) = 0` of the local gamma factors at `w` of the irreducible summands of
`L²([G'])` are bounded below; and for every bound `N` there is one open subgroup of `G'(E_w)`
that fixes a nonzero vector in every summand whose gamma factor at `w` has order at most `N`.

This proposition is the split-place specialization of `DivisionMemberGammaLevelStatement` (module
`Langlands.Automorphic.DivisionMemberGammaLevelStatement`): its Lean definition is that of
`DivisionMemberGammaLevelStatement` with the hypothesis on `w` restricted to its second case,
`E_w ⊗[E] A ≃ M_n(E_w)`. To derive the full statement, combine this split-place case with the case
in which `E_w ⊗[E] A` is a division algebra.

## Library notation

As on the page of `DivisionMemberGammaLevelStatement`: `G'` is the unit group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `L²([G'])` is
`Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')`, `R'` is
`RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`,
`PlaceGroupPoints E G' (.inr w)` is `G'(E_w)` and `AdelicGroupPoints.ofPlace E G' (.inr w)` its
inclusion into `G'(𝔸_E)`. `IsMemberGammaFactor` and `orderAtZero` are defined in
`Langlands.Automorphic.DivisionMemberGammaFactor`.

## The statement

`DivisionMemberGammaSplitLevelStatement` is the following proposition. Let `E` be a number field,
`r : ℕ`, and `A` a central `E`-algebra of dimension `(r + 1)²` in which every nonzero element is a
unit, with `hG'` the connected reductivity of its unit group scheme `G'`. Let `w` be a finite place
such that `E_w ⊗[E] A ≃ M_{r+1}(E_w)` as `E_w`-algebras (`Nonempty` of an algebra isomorphism).
Let `ψ` be a unitary additive character of `E_w` different from `1`. Call a *pair* a subspace `T`
of `L²([G'])` with `IsIrreducibleSubrepresentation R' T` together with a rational function
`gam ≠ 0` such that `IsMemberGammaFactor hG' w ψ (r + 1) T gam`. Then:

1. there is an integer `c` with `c ≤ orderAtZero gam` for every pair `(T, gam)`;
2. for every integer `N` there is an open subgroup `U` of `G'(E_w)` such that, for every pair
   `(T, gam)` with `orderAtZero gam ≤ N`, some `x ∈ T`, `x ≠ 0`, satisfies
   `R'(ofPlace (.inr w) b) x = x` for all `b ∈ U`.

## Why the statement is true

Write `n = r + 1`, `X = q_w^(-s)`, and `π = T_w` for the component of `T` at `w`, an irreducible
admissible representation of `G'(E_w) ≅ GL_n(E_w)`. As on the page of
`DivisionMemberGammaLevelStatement`, `gam` is a nonzero constant times the Godement–Jacquet factor
`γ(s, π, ψ) = ε(s, π, ψ) L(1 − s, π̃) / L(s, π)` (Godement–Jacquet, Theorem 3.3), and, for
`ψ(x) = ψ⁰(b x)` with `ψ⁰` of conductor `𝒪_w`, its order at `X = 0` is
`a(π) + n ord_w(b) + d(π̃)`, where `a(π)` is the exponent of `X` in `ε(s, π, ψ⁰)` and
`d(π̃) ≥ 0` the degree of `L(s, π̃)⁻¹` (change of character, Deligne–Kazhdan–Vignéras B.1.e).

At a split place, step 6 of the page of `DivisionAlgebraHeckeClassFinitenessStatement` (module
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`) shows, for every irreducible
admissible `π` of `GL_n(E_w)`, that `a(π) ≥ 0` and that `π` has a nonzero vector fixed by the
principal congruence subgroup of level `max(1, a(π))`: embed `π` in a representation parabolically
induced from supercuspidal representations, apply the multiplicativity of Godement–Jacquet
(Theorem 3.4) and the newform theorem of Jacquet–Piatetski-Shapiro–Shalika (§5.1) to the
supercuspidal factors, and lift fixed vectors (Casselman). So `c = n ord_w(b)` works, and for `N`
the principal congruence subgroup of level `max(1, N − n ord_w(b))`, transported to `G'(E_w)` by an
isomorphism `E_w ⊗[E] A ≃ M_n(E_w)`, is a valid `U`: a pure tensor of `T ≅ ⊗'_v T_v` whose
`w`-component is a nonzero fixed vector of `π` is fixed by `R'(ofPlace (.inr w) b)` for `b ∈ U`.

## Comparison with the sources

DKV B.1.d states the conductor criterion for `D^×` and, for `GL(n, F)`, invokes the newform
subgroups of Jacquet–Piatetski-Shapiro–Shalika (printed p. 80). The newform theorem applies to
generic representations; the passage to all irreducible representations through parabolic
induction is the argument of step 6 cited above. The statement is phrased through the summands `T`
of `L²([G'])` and their gamma factors (`IsMemberGammaFactor`), not through the local
representation `π`.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.d, printed pp. 79–80: the conductor criterion and the newform subgroups for
  `GL(n, F)`. B.1.e, printed p. 80: the change-of-character formula.
* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Theorem 3.3, printed pp. 30–31: the local factors.
* H. Jacquet, I. I. Piatetski-Shapiro, J. Shalika, *Conducteur des représentations du groupe
  linéaire*, Math. Ann. 256 (1981), 199–214. Registered source `jpss-1981-conductor`, SHA-256
  `986b06d6c16221fd55f04480604a1b17bf11004a704ab16b78acdd131ae6d49d`. Section 5.1, printed
  p. 211: the newform criterion for generic irreducible representations.
* The further local sources at split places (Jacquet's 2012 correction, Casselman 1995,
  Bernstein–Zelevinsky 1977) are those listed on the page of
  `DivisionAlgebraHeckeClassFinitenessStatement`.
