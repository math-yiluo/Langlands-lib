# `κ`-lifts of generic unitary representations with nonvanishing twisted trace

`Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement`
states that every irreducible generic unitary representation of `GL_m(E)`
has a `κ`-lift to `GL_{md}(F)` whose twisted distribution is not zero on the
test functions with regular support. It asks for neither irreducibility,
genericity nor unitarizability of the lift; those are in
`CyclicInductionGenericUnitaryLiftStatement`.

## The statement

The setting is that of `CyclicInductionDiscreteSeriesLiftStatement`: `F` a
nonarchimedean local field of characteristic zero; `E/F` a finite extension
with its module topology and an `F`-automorphism `σ₀` with
`IsCyclicAlgebra σ₀ d`; `m > 0`; a continuous character `κ : Fˣ →* Circle`
whose kernel is the norm group `LocalClassField.normSubgroup F E`; an
`F`-basis `b` of `E` indexed by `Fin d`; and `e₀ ≠ 0` with
`σ₀ e₀ = (-1)^{m(d-1)} e₀`.

Let `τ` be an admissible unitarizable representation of `GL_m(E)` on a
complex vector space in `Type uW`, generic for some nontrivial continuous
unitary additive character `ψ` of `E` (after the reindexing along `r + 1 = m`;
`Whittaker.IsGeneric` includes irreducibility). The statement gives a space
`V` in `Type (max u uV)`, an admissible representation `π` of `GL_{md}(F)` on
it, a linear endomorphism `A` and a scalar `c` with

```text
IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c,
```

and such that for every Haar measure `μG` on `GL_{md}(F)` (Borel σ-algebra)
some Schwartz–Bruhat function `φ` with `IsRegularSupported φ` has
`twistedDistribution μG π hπ A φ = tr(π(φ) ∘ A) ≠ 0`.

## Sources and the intended lift

Henniart–Lemaire (2010), 2.9 (printed pp. 52–53), record that every
irreducible generic unitary representation `τ` has a `κ`-lift, by
Henniart–Herb, Theorem 5.6: `τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}` with irreducible
square-integrable `η_a` and `|s_a| < 1/2` (Tadić, Theorem D; Henniart–Herb 2.3),
and the lift is `π₁ν^{s₁} × ⋯ × π_rν^{s_r}` with the lifts `π_a` of the `η_a`
(Henniart–Herb, Theorem 8.1 (A)(i)) and the induced operator. Their 4.10
(printed p. 77) uses, in a global comparison, that the twisted character of
the lift does not vanish identically on the regular set, so that matching
functions with regular support have nonzero traces. The route note
`notes/harris/restricted-cyclic-inputs-route.md` (R2, K6, item 5) uses exactly
these two properties of the lift of a generic unitary component.

The statement asks less than Henniart–Herb's Theorem 5.6: the induced
representation `π₁ν^{s₁} × ⋯ × π_rν^{s_r}` with the induced operator serves
as the lift whether or not it is known to be irreducible. Henniart–Lemaire,
3.5 (printed p. 56), construct the induced operator from the operators of the
blocks without assuming the induced representation irreducible; Henniart–Herb,
§4.6, and Henniart–Lemaire, 3.7 (printed p. 58), prove the lift identity for
irreducible induced representations. The extension of that identity to the
possibly reducible induced representation is the parabolic lift without
irreducibility of the induced representations that a proof of this statement
can use.

The nonvanishing of the twisted trace on the regular set does not follow from
the nonvanishing of the twisted characters of the blocks alone, since the
terms of the twisted formula for induced characters can cancel at a given
point. It follows from a constituent of multiplicity one. Each block
`π_aν^{s_a}` is irreducible, hence of the form `⟨a_a⟩` for a unique
Zelevinsky multisegment `a_a` (Zelevinsky, Theorem 6.1, printed p. 188).
The block is `κ`-stable, since `π_a` is a `κ`-lift and `κ` commutes with the twist by
`ν^{s_a}`; as twisting by `κ ∘ det` twists every segment, `κ a_a = a_a`. By
Zelevinsky, Proposition 8.4 (printed p. 196), the constituent
`ρ₀ = ⟨a₁ + ⋯ + a_r⟩` occurs in the induced representation with multiplicity
one, and it is `κ`-stable because `κ(a₁ + ⋯ + a_r) = a₁ + ⋯ + a_r`. The
induced operator is invertible; taking traces along a filtration of the
induced representation that the operator preserves, the twisted character of
the lift is on the regular set a linear combination of the twisted characters
of its pairwise non-isomorphic `κ`-stable irreducible constituents, in which
`ρ₀` has a nonzero coefficient because the operator induces an isomorphism on
its single copy. These twisted characters are linearly independent on the
regular set (Henniart–Herb 3.9, Corollary, printed p. 143), so the
combination is not identically zero there, and the characteristic function of
a small compact open neighbourhood of a regular point where it does not
vanish is a test function with nonzero twisted trace for every Haar measure.
This module states the proposition and does not prove it.

## Sources

- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
  2.9, printed pp. 52–53; 3.5, printed p. 56; 3.7, printed p. 58; 4.10,
  printed p. 77.
  [DOI](https://doi.org/10.1515/CRELLE.2010.059)
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  2.3, printed p. 137; 3.9, Corollary, printed p. 143; 4.5 (b) and 4.6,
  printed pp. 149–150; Theorem 5.6, printed p. 153; Theorem 8.1, printed
  p. 173.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II.
  On irreducible representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980),
  165–210. `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  Theorem 6.1, printed p. 188; Proposition 8.4, printed p. 196.
- M. Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-archimedean case)*, Ann. Sci.
  ENS (4) 19 (1986), 335–382. `tadic-1986-unitary`, SHA-256
  `08e4e1e7c1ccc1e340999287867bc0448f3d8f4bab49906fbf1deda866ae4683`.
  Theorem D, printed pp. 338–339.
