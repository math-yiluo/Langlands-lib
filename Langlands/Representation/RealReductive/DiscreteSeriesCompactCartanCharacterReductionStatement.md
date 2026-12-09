# Compact Cartan character formula from the parametrization

`Langlands.RealReductive.DiscreteSeriesCompactCartanCharacterReductionStatement`
asserts, for every linear real reductive group `R` on `G` with a Borel
measurable structure on `⁰G`, that
`DiscreteSeriesParametrizationStatement R` implies
`DiscreteSeriesCompactCartanCharacterStatement R`.

The hypothesis concerns an inner-type `G` with connected `⁰G` and its slice
`S = R.zeroReductive hR`, a real reductive structure on `⁰G` with compact
centre. Its first clause attaches to every irreducible discrete series `δ`
of the slice a regular Harish-Chandra parameter `λ` with
`S.IsDiscreteSeriesOfParameter 𝔱 λ μ₀ δ`. That predicate already contains a
regular character function of `δ` on the slice satisfying
Harish-Chandra's compact Cartan formula
(`IsDiscreteSeriesCharacterFormula`). The fourth clause gives the
infinitesimal character of `δ` from `λ`.

The conclusion is the same formula for a discrete series `π` of `G` modulo
the split component `A_G`, on which `A_G` acts by the inverse of a continuous
character `η`. The mathematical content of the implication is the passage
between `G` and `⁰G` given by the product decomposition `G = ⁰G × A_G`
(`SplitComponentProductStatement`). The restriction `δ` of `π` to `⁰G` is
irreducible and square integrable on the slice, and the slice group
`S.zeroGroup` is all of `⁰G`, so a Haar measure on `⁰G` pulls back to the
slice. A test function `f` in `TestFunction R η` restricts to a test
function on the slice, and the operator `∫_{⁰G} f(g) π(g) dμ(g)` is the
integrated operator of `δ` for that restriction. Hence the regular character
function of `δ` on the slice is a regular character function of `π` at `η`. The regular elements of `⁰G` for
`R` and for the slice coincide, because the adjoint action of `⁰G` on the Lie
algebra of `A_G` is trivial.

Harish-Chandra, *Discrete Series for Semisimple Lie Groups II. Explicit
Determination of the Characters* (1966), Theorem 16, printed p. 96, proves
the formula for acceptable semisimple groups (§39, printed p. 90). For
every regular parameter `λ` in the lattice there is a unique discrete
series class `ω(λ)` whose character is `(-1)^q ε(λ) Θ_λ`; every discrete
series class arises in this way, and `ω(λ₁) = ω(λ₂)` exactly when `λ₁` and
`λ₂` are conjugate under the Weyl group `W_G` of `G` relative to the
compact Cartan subgroup.
Knapp, *Representation Theory of Semisimple Groups* (1986), §XII.3, works
under the assumption, stated in its opening paragraph on printed p. 436,
that the half-sum `ρ` (written `δ_G` there) of the positive roots is
analytically integral. Under that assumption Theorem 12.7 (a)–(b), printed
p. 436, gives, for the discrete series `Θ_λ` attached to a nonsingular `λ`
with `λ + ρ` analytically integral, the numerator of the character on the
compact Cartan subgroup and the infinitesimal character `χ_λ`. Without it
the unshifted numerator need not be a function on the compact Cartan
subgroup: for `SO(3)` and `λ = ρ` it changes sign under a full rotation.
The two Library statements avoid the assumption: they take `λ` in the
shifted lattice and use the characters with differentials `wλ - ρ`. In the same book, Theorem 9.20, printed p. 310, constructs the
family and identifies equivalence with compact Weyl conjugacy, and Theorem
12.21, printed pp. 454–455, proves that it exhausts the discrete series.
