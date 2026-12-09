# Unfolding and positivity for the Kazhdan–Patterson constant-term test

`Langlands.KazhdanPatterson.kpConstantTermTestUnfolding` proves
`KPConstantTermTestUnfoldingStatement`. The compactly supported tests in
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
§I.3.4, pp. 45–46, motivate the cutoff. The two steps of the unfolding on
the cover parallel the pairing identities for Paley–Wiener data with fixed
unitary central character in §II.1.12, pp. 99–100.

The identity enveloping derivative gives a moderate-growth bound for the form.
Together with the weighted pseudo-Eisenstein majorant, this gives a finite lower
integral for the sum of absolute values of the pairing terms. Right multiplication
permutes the parabolic cosets, so both this sum and the pairing descend to the
rational quotient. The proof transfers their integrals to a strict Borel fundamental
domain. Its translates by the parabolic coset representatives form a fundamental
domain for the rational parabolic, on which unfolding identifies the pairing with
the integral of the form times the test function.

At each cut, the test function is invariant under the lifted block radical and
therefore factors out of its probability average. The block-averaging lemma
preserves continuity, rational parabolic invariance, integrability, and the
integral of the product. Iterating over the cuts gives zero integral for the
product of the constant term and its test function. Its real part is the squared
norm of the constant term times the nonnegative cutoff. This real part vanishes
almost everywhere on the fundamental domain and hence, by invariance, almost
everywhere on the cover. Continuity and positivity of Haar measure on open sets
give pointwise vanishing and the asserted cutoff identity.

The proof uses the continuity and invariance supplied by `IsKPCuspidalTest` and
the integrability supplied by the majorant hypothesis. Given these inputs, the
argument uses nonnegativity of the cutoff. The theorem retains the statement's
continuity and compact support hypotheses on the cutoff.
