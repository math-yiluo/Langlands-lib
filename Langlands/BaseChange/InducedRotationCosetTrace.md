# The trace of a normalized induction at a rotation coset

Let \(F\) be a nonarchimedean local field with uniformizer \(\varpi\), and write
\(K_N=\mathrm{GL}_N(\mathcal O_F)\). Let \(e>0\), \(es=ek=N>0\), and let
\(d\in\mathbb Z\) be coprime to \(e\). For block shapes \(\alpha\) of \(s\)
and \(\mu\) of \(k\), take \(C=\alpha^e\) by repeating \(\alpha\) and
\(B=e\mu\) by multiplying each part of \(\mu\) by \(e\). Write \(I_X\) for the
standard parahoric of shape \(X\) and \(\zeta_b\) for the Iwahori rotation in
rank \(b>0\).

For each block \(j\), let \(\pi_j\) be an admissible representation of
\(\mathrm{GL}_{e\mu_j}(F)\) with Haar measure giving \(K_{e\mu_j}\) volume one.
Assume its trace at

\[
[K_{e\mu_j}:I_X]\,1_{\zeta_{e\mu_j}^{d\mu_j} I_X}
\]

is \(w_j\) when \(X=(1,\ldots,1)\) and zero for every other block shape \(X\).
In Lean this test is `rotationCosetTest hϖ X (d * μ.size j)`. Then the trace
of the normalized induction from the parabolic of type \(B\), applied to
\([K_N:I_C]\,1_{\zeta_N^{ds}I_C}\) using Haar measure giving \(K_N\) volume one,
is

\[
\#\{a\in M(\alpha,\mu)\mid a_{ij}\le 1\text{ for all }i,j\}
\prod_j w_j .
\]

Here \(M(\alpha,\mu)\) is the set of nonnegative integer tables with row sums
\(\alpha_i\) and column sums \(\mu_j\), represented by `Tables α μ`.
`inducedRotationCosetTrace` proves `InducedRotationCosetTraceStatement`.

## Proof

`distribution_normalizedProductInduced` specializes `TwistedVanDijk.twistedVanDijk`
to the identity automorphism and identity intertwiners.
`kappaParabolicConstantTerm_one` identifies the constant term at the trivial
determinant character with `normalizedParabolicConstantTerm`. The evaluation
`kappaParabolicConstantTerm_apply_unipotentSubgroup` supplies the radical and
compact integrals in the van Dijk formula. Thus the original trace equals the
Levi tensor trace on the normalized constant term. The Levi Haar measure
`orbitalDescentLeviHaar` gives the product of the \(K_{e\mu_j}\) volume one and
is right as well as left invariant, so this trace is invariant under Levi
conjugation.

`distribution_constantTerm_eq_sum_tables` applies Lemma IV 3(i) to this trace.
The term indexed by \(a\in M(\alpha,\mu)\) is the trace at a product of rotation
tests, one for each column of \(a\). The shape of the test in block \(j\)
is `periodicShape α μ a e j`, which repeats column \(j\) exactly \(e\) times
and drops its zero entries. Haar uniqueness identifies the normalized Levi
measure with the product of the normalized block measures.
`distribution_external_piTensor_of_mass` then uses
`distribution_external_piTensor` to factor the trace.

`genShape_eq_singletons_iff` uses the fibers of the block index map to show that
the shape obtained by deleting zeros has only singleton blocks exactly when
every original part is at most one. Since \(e>0\), each entry of the column
occurs in the repeated composition. By `periodicShape_eq_singletons_iff`, the
block trace hypothesis therefore makes the tensor trace zero if any entry of
\(a\) exceeds one and gives \(\prod_j w_j\) for every table that passes this
condition. Summing over the filtered tables gives the formula.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires: un lemme fondamental*, Canadian J. Math. 43 (1991), 852–896,
Lemma IV 3(i) (printed p. 863) and the proof of Lemma V 11, formula (1)
(printed p. 877). In the latter proof the induced factors are unramified
determinant twists of Steinberg representations, and Lemma V 9 supplies the
values of their block traces. The theorem here takes the block trace
evaluation as a hypothesis and retains the cardinality of \(M^1(\alpha,\mu)\).
[Waldspurger 1991](https://doi.org/10.4153/CJM-1991-049-5)
