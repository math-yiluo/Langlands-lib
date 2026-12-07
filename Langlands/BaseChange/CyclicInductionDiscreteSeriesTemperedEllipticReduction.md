# Reduction: `κ`-lifts of discrete series are tempered, by `κ`-ellipticity

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedEllipticReduction`
follows Henniart–Herb's proof of 5.3, Corollary 2 (1995, printed p. 152). It derives
`CyclicInductionDiscreteSeriesTemperedStatement` (an irreducible admissible `κ`-lift of an
irreducible square-integrable representation of `GL_m(E)` is tempered) from three statements:

- `CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW}`, Henniart–Herb Theorem 8.1 (A)(i).
  An irreducible square-integrable `τ` has a `κ`-lift that is irreducible, admissible,
  unitarizable and generic.
- `CyclicInductionKappaLiftEllipticStatement.{u, v, uV, uW}`, from (3.11) and Proposition 5.2.
  For a `κ`-lift `π` of such a `τ` and every Haar measure, `tr(π(φ) ∘ A) ≠ 0` for some
  Schwartz–Bruhat `φ` supported in the regular elliptic set.
- `CyclicInductionKappaEllipticGenericTemperedStatement.{u, v, uV}`, from 5.3, Lemma and
  Corollary 1, with 4.6, Lemma 2, and unitarity. An irreducible admissible unitarizable generic
  representation with a `κ`-intertwiner whose twisted distribution is nonzero on such a `φ` is
  tempered.

Uniqueness of `κ`-lifts (Henniart–Herb 3.11, Corollary) enters through its proof
`cyclicInductionKappaLiftUnique` (module `Langlands.BaseChange.CyclicInductionKappaLiftUniqueProof`),
not as a hypothesis.

The module defines

```text
CyclicInductionDiscreteSeriesTemperedEllipticReductionStatement.{u, v, uV, uW} :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW} →
  CyclicInductionKappaLiftEllipticStatement.{u, v, uV, uW} →
  CyclicInductionKappaEllipticGenericTemperedStatement.{u, v, uV} →
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}
```

and proves it as `cyclicInductionDiscreteSeriesTempered_of_elliptic`. Here `u` is the universe
of the base field `F`, `v` that of the extension `E`, `uV` that of the space of the lift and
`uW` that of the space of the discrete series.

None of the three hypotheses mentions L-functions. In particular the proof does not use the
L-factor identities of Henniart–Herb Theorem 5.1 (b) (`CyclicInductionKappaLiftSelfPairLFactorStatement`,
`CyclicInductionDiscreteSeriesPairLFactorStatement`).

## The proof of `cyclicInductionDiscreteSeriesTempered_of_elliptic`

Fix the data of the target statement and an irreducible admissible `π` on `V` with
`IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c`.

1. Lift existence, applied to `τ`, gives a representation `π'` on some `V' : Type uV`, with
   `hπ'`, `A'` and `c'`. `π'` is irreducible, unitarizable and generic, and
   `IsKappaLift b κ σ₀ e₀ τ hτ π' hπ' A' c'` holds.
2. `cyclicInductionKappaLiftUnique.{u, v, uV, uV, uW}`, applied to the two lifts `π'` and `π` of
   `τ`, gives an equivalence `e : π'.Equiv π`.
3. With the Borel σ-algebra on `GL_{md}(F)` and the Haar measure `Measure.haar`, the
   `κ`-ellipticity statement for `π'` gives `φ` with `IsEllipticSupported φ` and
   `twistedDistribution Measure.haar π' hπ' A' φ ≠ 0`.
4. The second component of `IsKappaLift` for `π'` is `IsKappaIntertwiner κ π' A'`. The
   temperedness statement, applied to `π'`, `A'`, `Measure.haar` and `φ`, gives
   `IsTemperedRep π'`.
5. `isTemperedRep_iff_of_equiv e` transfers temperedness to `π`.

The topological instances of `GL_{md}(F)` are those of `LocalFieldTopology`, as in the
statements. The proof applies the input statements to `π'` rather than to `π`. So
genericity and unitarity, which lift existence asserts for `π'`, need not be transported along
the equivalence.

## Relation to the source

Henniart–Herb's proof of 5.3, Corollary 2, reads: "By formula (3.11) and Proposition 5.2, `π`
is `κ`-elliptic, hence essentially `κ`-discrete. The last assertion comes from Theorem 5.1 (a)
i." Here "its `κ`-lift" is the generic lift of Theorem 5.1 (a)(i), which in the source is
deduced from the global comparison of §§7–8 (Theorem 8.1). Corollary 1 needs genericity, and
the step from essentially `κ`-discrete to `κ`-discrete needs unitarity. Both are properties of
that lift. The reduction follows this argument:

- `CyclicInductionDiscreteSeriesLiftStatement` provides the generic unitarizable lift;
- `cyclicInductionKappaLiftUnique` identifies it with the given lift;
- `CyclicInductionKappaLiftEllipticStatement` is the first sentence of the proof;
- `CyclicInductionKappaEllipticGenericTemperedStatement` is Corollary 1 together with the
  unitarity step.

Henniart–Lemaire (2010), 2.9 (printed p. 53), record the conclusion that every discrete series
of `GL_m(E)` has a tempered `κ`-lift.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Source ID `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page =
  printed page − 130). Proposition 3.11 and Corollary, printed pp. 144–146; 4.6, Lemma 2,
  printed p. 150; 5.1–5.3, printed pp. 150–152; Theorem 8.1 (A)(i), printed p. 173.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`, SHA-256
  `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`. 2.9, printed p. 53.
