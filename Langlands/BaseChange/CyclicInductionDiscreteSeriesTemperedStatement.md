# `κ`-lifts of discrete series are tempered

`Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement` states
that an irreducible `κ`-lift of an irreducible square-integrable
representation is tempered: Henniart–Herb, 5.3, Corollary 2.

## The statement

The setting is that of `CyclicInductionDiscreteSeriesLiftStatement`: `F` a
nonarchimedean local field of characteristic zero, `E/F` a finite extension
with its module topology and `σ₀` with `IsCyclicAlgebra σ₀ d`, `m > 0`, a
continuous `κ : Fˣ →* Circle` with kernel the norm group, an `F`-basis `b` of
`E` and `e₀ ≠ 0` with `σ₀ e₀ = (-1)^{m(d-1)} e₀`.

Let `τ` be an irreducible representation of `GL_m(E)` that is
square-integrable (`JacquetLanglands.IsSquareIntegrable`, which includes
admissibility), and `π` an irreducible admissible representation of
`GL_{md}(F)` with a linear endomorphism `A` and a scalar `c` such that
`IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c`. Then `π` is tempered:
`IsTemperedRep π` (from `Langlands/BaseChange/PseudoCoefficient.lean`: for
every Haar measure on `GL_{md}(F)` modulo its centre, `π` is admissible, has a
unitary central character and matrix coefficients in `L^{2+ε}` for every
`ε > 0`).

## Relation to the source

Henniart–Herb, 5.3 (printed pp. 151–152), call `π` `κ`-discrete if it is
tempered and not of the form `I(π₁ × ⋯ × π_r)` with tempered `κ`-stable `π_i`
and `r > 1`. Corollary 2 of 5.3: if `τ` is essentially discrete with
`κ`-lift `π`, then `π` is essentially `κ`-discrete, and `κ`-discrete if `τ` is
discrete. The proof uses the character identity of Proposition 3.11, the
linear independence of the characters of essentially square-integrable
representations on the elliptic set (Proposition 5.2, after the
Jacquet–Langlands correspondence), Lemma 5.3, and Theorem 5.1 (a)(i) for the
unitarity. Henniart–Lemaire (2010), 2.9 (printed p. 53), record that every
discrete series of `GL_m(E)` has a tempered `κ`-lift.

A `κ`-lift is unique up to isomorphism (Henniart–Herb 3.11, Corollary), so
the statement concerns every irreducible `π` with `IsKappaLift` for `τ`.
This module states the proposition and does not prove it.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  5.1–5.3, printed pp. 150–152; Proposition 3.11 and Corollary, printed
  pp. 144–146. [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
  2.9, printed p. 53. [DOI](https://doi.org/10.1515/CRELLE.2010.059)
