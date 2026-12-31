# Discrete comparison from separate trace formulas and a common multiplier

`InsertedTests.Statement` is a conditional form of the proposition of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, p. 1230. For a test $f$ with unit outside the given level
$V$, the conclusion compares each ordinary discrete trace with its
endoscopic counterpart, indexed by infinitesimal character and outside
Hecke character. It gives the identity both on the common spectrum and
for the normalized trace at frequency zero with every matching family.

## Hypotheses at the initial level

Use an adelic proper Levi map, discrete models of the ambient group and
of the selected Levi, a realized ambient spectrum and an exhaustive full
endoscopic family with its transfer inputs. The original level contains
the ramification set. The central lifts must be compatible with transfer
and the discrete spectra have the displayed counting hypotheses.
`Inputs` lists the named results used for the implication, including
`PeakComparison.Statement` for passage to individual labels and
`TraceInsertion.Statement` for the integrated comparison.

## Requirements after Hecke insertion

For each insertion of the outside Hecke algebra into $f$, `Level` is
required at some enlargement $W$ of $V$. All the following objects refer
to this insertion and this enlarged level. An insertion may involve a
sum of double cosets. The geometric comparison is consequently imposed
on finitely many summands of each translated iterate, including the
zeroth iterate. The finite decomposition can vary with the iterate and
translation.

* $g(p)$ consists of the height modulations starting at the inserted
  test. A test set $U$ contains the family. Matching tests and regularity
  of the source traces are required as in `EndoscopicFrequency`.
* For every ambient translation $X$ the initial Levi cut $h_0(X)$
  satisfies `LeviPeak.Absolute`, the bound used from X.7.3, p. 1231.
  A common set $s$ contains every label with a nonzero initial frequency
  at any $X$. Its shifts $\xi_j$ are Hermitian and satisfy
  `PeakOrbit.ImaginaryShift`, with a uniform real-size bound at zero.
* **Simultaneous multiplier hypothesis.** For each positive bound and
  Hermitian target inside it, a multiplier $m$ acts on $U$, takes value
  one at the target and contracts all other Hermitian characters inside
  the bound. It is continuous along the indicated shifts in $s$. There
  are actual ambient operator iterates with the outside unit and Levi
  cuts $h(X,n)$ starting at $h_0(X)$. Their integrable height functions
  satisfy
  $$
    H_{X,n,j}=\mathcal F^{-1}\big(p\mapsto
    m(\xi_j(p))^n\mathcal F(H_{X,0,j})(p)\big).
  $$
  This is the height formula of X.7.1, pp. 1227–1228, iterated as in
  X.7.2 (3). It is required for all labels, including those outside $s$.
* At every central translate of these iterates satisfying the specified
  phase, initial value, operator recurrence and unit conditions, whenever
  the height series at zero is summable, `Parts` expresses the family
  and its Levi function pointwise as finite sums. Each summand is a
  family of modulations with a `TraceInsertion` presentation. Its
  geometric test has finite regular support and two finite cuspidal
  places. The ordinary and individual stable formulas and the selected
  Levi trace formula refer to this summand and its cut. Require
  integrability of each summand's ambient difference and summability
  of its height series at zero.
* The total family has its own spectral expansion with matching tests.
  Require additivity of the ordinary trace, of each individual stable
  trace and of each height coefficient at zero across the finite
  decomposition. These are explicit compatibility conditions on
  evaluations at the tests in question. The common scalar allows the
  comparison identities to be summed before outside Hecke separation.
  The regular comparisons at infinity, finite comparison coordinates,
  geometric and spectral induction conditions and the implication to
  weighted character comparison are those of `AdelicInduction` for
  the proper terms of these same ambient expansions. The finite charts
  agree with those of every geometric summand.

These are sufficient hypotheses. They include analytic inputs from the
twisted trace formula, the individual stable formulas of spectral
stabilization and the joint action of the multiplier. Existence of these
compatible realizations and finite decompositions is a separate input.
The statement uses the uniform scalar, the
integrated difference identity and frequency decay needed in the
reduction to the original pairs.
