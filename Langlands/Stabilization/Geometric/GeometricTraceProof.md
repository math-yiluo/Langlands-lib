# Proof of the trace equations and orbital subtraction

`geometricTrace` proves `GeometricTraceStatement` following the definitions at the start of §10 and the subtraction of (7.6) on p. 132 of James Arthur, *A stable trace formula I. General expansions*. Write $I$ for `invariant`, $P$ for `proper`, the finite sum of the smaller traces composed with transfer, and $P_{\rm orb}$ for `blockSum (properSum orbital)`, the sum of the proper orbital distributions. The proof splits on whether $G$ is quasi-split.

**Defining equations.** If $G$ is quasi-split, then $I^{\mathcal E}=I$ by the definition of `endoscopic`, and $S^G=I-P$ by the definition of `residual`, so $P+S^G=I=I^{\mathcal E}$. Otherwise $I^{\mathcal E}=P$ and the added term is $0$. The normalization $I^{\mathcal E}=I$ for quasi-split $G$ is the first branch of the definition.

**Uniqueness.** Let $I'$ and a family $S'$ indexed by proofs of quasi-splitness satisfy the two equations. If $G$ is quasi-split, the normalization gives $I'=I=I^{\mathcal E}$, and the first equation gives $S'=I-P=S^G$ on every proof of quasi-splitness. Otherwise the first equation gives $I'=P=I^{\mathcal E}$, and both families have empty domain, so they agree by function extensionality.

**Stably null tests.** The kernel of the quotient map is the stably null subspace (`Submodule.ker_mkQ`). So a stably null test has class $0$, and `lowerValue`, the smaller trace evaluated on the class of a test, vanishes on it.

**Matched tests.** Let $g$ be a family of tests with $g_e$ matching $f$ for every proper elliptic representative $e$. The index type of the representatives is finite, so `proper` applied to $f$ is a finite sum of the values $\iota(G,G')\,\widehat S^{\widetilde G'}(\mathrm{transfer}_e f)$. By `onMatch`, $\mathrm{transfer}_e f$ is the class of $g_e$, which gives $P(f)=\sum_e \iota(G,G')\,\mathrm{lowerValue}_e(g_e)$.

**Orbital subtraction (10.6).** The auxiliary lemma `subtract_orbital` expands `difference`, `endoscopicForm` and `residualForm` and shows that the left side of (10.6) is $P(f)-P_{\rm orb}(f)$ in both cases. If $G$ is quasi-split it equals
$$(I(f)-I_{\rm orb}(f))-\bigl((I-P)(f)-(I_{\rm orb}(f)-P_{\rm orb}(f))\bigr),$$
in which the invariant terms cancel. Otherwise it is $P(f)-P_{\rm orb}(f)-0$. Under orbital `FormSupport` and `ProperTransfers.Matches`, the last conclusion of `properExpansion` evaluates $P_{\rm orb}(f)$ on the same matched family as $\sum_e \iota(G,G')\,\mathrm{lowerForm}_e(g_e)$. Subtracting the two finite sums term by term gives the asserted sum of auxiliary differences.
