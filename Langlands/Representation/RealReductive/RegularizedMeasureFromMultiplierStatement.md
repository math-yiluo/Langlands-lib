# Regularized central measures from Casimir multipliers

Module `Langlands.Representation.RealReductive.RegularizedMeasureFromMultiplierStatement`,
statement `Langlands.RealReductive.RegularizedMeasureFromMultiplierStatement`. Nothing is
proved here.

Labesse (1991, Proposition 4) regularizes a central measure `φ dk` on `K` by Arthur's Casimir
multipliers: the regularized measure is a smooth bi-`K`-finite function supported near `K`,
and it has the same traces as `φ dk` on the representations where the multiplier is `1`. This
statement records that construction as an implication between statements of the Library.

## Statement

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` and a measurable structure on
`⊤ : Subgroup G` that is its Borel structure (`[MeasurableSpace (⊤ : Subgroup G)]`,
`[BorelSpace (⊤ : Subgroup G)]`), `RegularizedMeasureFromMultiplierStatement R` is the
implication: if

- `KFiniteMultiplierStatement R`: for a smooth automorphism `σ` of `G` preserving `K` of the
  allowed kind, a Casimir form `B` invariant under its differential, a basis adapted to `B`
  with central Casimir element `Ω`, and a Haar measure `μ` on `⊤`, there are linear maps
  `a ↦ a_α` for the Casimir multipliers `α`, from the `K`-finite distributions `R(𝔤, K)` and
  from the bi-`K`-finite test functions to the bi-`K`-finite test functions, with the
  properties (M1)–(M4) (the action of `a_α` on a representation with infinitesimal character
  `χ` is `H_α(χ(Ω))` times that of `a`; compatibility with convolution and with `σ`; support in
  `K · exp(𝔭_r)`; and, for every `w₀ ∈ ℂ`, multipliers with radii tending to `0` that equal
  `1` at `χ(Ω) = w₀` and approximate `h dk`), and
- `TraceAdditivityStatement R`: for groups of inner type and a smooth compactly supported
  test function, traces are additive along a closed invariant subspace and its quotient, agree
  on infinitesimally equivalent admissible representations, and factor through the
  Grothendieck group of admissible `(𝔤, K)`-modules of finite length,

then `RegularizedMeasureExistenceStatement R`: under `R.IsConnectedRealPoints`,
`ConnectedSpace G` and `R.zeroGroup = ⊤`, a continuous, `K`-finite class function `φ` on `K`
whose measure `φ dk` has trace `0` on every irreducible admissible representation on which the
Casimir element of the trace form acts by a scalar other than `c` has the traces of a smooth,
compactly supported, bi-`K`-finite function with support in any given neighbourhood of `K`,
on every admissible representation of finite length.

The universe levels of the three statements agree: `u` for `𝔸`, `v` for `G` and `w` for the
Hilbert spaces of the representations of `G`.

## Scope

`KFiniteMultiplierStatement` and `TraceAdditivityStatement` concern Haar measures on
`⊤ : Subgroup G` and need a measurable structure on it; the statement takes one as a
parameter, required to be the Borel structure, so the choice does not matter.
`RegularizedMeasureExistenceStatement` works on `R.zeroGroup` with its own measurable
structure and assumes `R.zeroGroup = ⊤`. `TraceAdditivityStatement` assumes that `R` is of
inner type; the Library proves that a connected `G` is of inner type
(`RealReductiveGroup.isInnerType_of_connectedSpace`), and `RegularizedMeasureExistenceStatement`
assumes `ConnectedSpace G`.

## Source

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §2, Proposition 4; J. Arthur, *A Paley–Wiener theorem for real reductive groups*,
Acta Math. 150 (1983), 1–89, Theorem III.4.2 and Corollaries III.4.3 and III.4.4, for the
multipliers.
