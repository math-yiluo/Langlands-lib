# Nonzero vectors fixed outside a finite set of places

In the proof of Proposition 3.5.1, Arthur, *The Endoscopic Classification
of Representations*, §3.5, p. 161, groups the pairs unramified outside
$S$ by their localizations, before (3.5.9). In Corollary 3.5.3, p. 164,
$S$ also contains the distinguished place. `HeckeOutsideVectorsStatement`
justifies the enlargement needed to include a representation in such a
comparison.

Let $R$ be an adelic `TestAction` on a nonzero Hilbert space. Take a
family $L_p$ of open finite levels satisfying `CompatibleLevels` for
the Hecke data. Thus after excluding finitely many primes the outside
subgroup has finite component in the specified compact open $K_f$.
For all sufficiently large finite sets $S$ of places containing the
infinite places, every `ProductAt` with outside levels contained in the
$L_p$ outside $S$ has a nonzero vector fixed by its `outsideUnits`.
These are the elements trivial on $S$ and in the indicated levels at
all remaining places. This assertion uses continuity of the action,
without an isometry hypothesis or a choice of normalization for $R$'s
Haar measure.

For a positive expansion choose compatible levels on each datum. Fix
any predicate $P$ on localizations. Suppose that for each datum $e$
and each initial finite set $V$ one can choose a localization satisfying
$P$ with $S\supseteq V$, a tensor model, $e$ among its selected data
and its target levels at $e$ contained in the chosen levels outside
$S$. Then for each spectral index and each $V$ there is a localization
satisfying $P$ with $S\supseteq V$ in which the index is active. The
choice can depend on the index. The tensor model supplies the assertion
that an inactive representation on a selected datum has zero outside
fixed space.
