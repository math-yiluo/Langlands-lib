# One test per component for signed character sums

The component convention in [AGIKMS, Remark 1.6.2 and §1.10](https://arxiv.org/abs/2410.13504v3) leads to testing sums of packet characters with signs. The following finite linear algebra argument refines the [coset criterion](CharacterLevels.md). Fix a parameter and a character level $C$. For each side $d$ it gives one test that detects vanishing of **all** signed sums on that side. It is an existence argument and gives no algorithm for choosing the coefficients.

For an assignment $\varepsilon:J\to\mathbb Z/2$ on the finite set of occurrences, `signRow` evaluates

$$
  L_\varepsilon(v)=\sum_{j\in J}(-1)^{\varepsilon(j)}v_{\pi_j}.
$$

Even occurrences with identical label may be assigned different signs. Compose each row with `characterValues` to get a linear functional on test functions. Let $U$ be the span of the indicators in the chosen coset basis on side $d$. For every row nonzero on some column, the corresponding functional cuts out a proper hyperplane in $U$. There are finitely many assignments. Over the infinite field $\mathbb C$, `Module.Dual.exists_forall_mem_ne_zero_of_forall_exists` gives a vector in $U$ outside all these hyperplanes. Induction on the span preserves the support condition. This proves `probe_exists`, including the case when all rows vanish on $U$.

`Probe.weight_iff` applies this test to any packet row. Each character value squares to one since doubling a sign gives zero. Thus each row is an instance of `signRow`. Vanishing on the test forces vanishing on the columns by construction, and vanishing on the columns implies vanishing on every test on that side by the coset basis property.

`Probe.distribution_iff` gives the same equivalence for the normalized distribution at $s+s_\psi$, where the second Arthur shift cancels the first. The side can be arbitrary. Finally `orthogonal_iff_probes` uses the two tests at zero and the block generators, selecting side $D(s)+1$ at each row. The tests can be chosen without knowing the pairing. They depend on the character level and the list of labels with its occurrences.
