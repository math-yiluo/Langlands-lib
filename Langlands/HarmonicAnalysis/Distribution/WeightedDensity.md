# Local density comparison and weighted bounds

Let \(X\) be a locally compact Hausdorff, totally disconnected, second
countable space with its Borel measurable structure, and let \(\mu\) be a
measure on \(X\). The theorem `ae_eq_of_density_eq_on_open` compares two
complex functions that are locally integrable for \(\mu\). If their
\(\mu\)-integrals against every Schwartz–Bruhat test supported in an open
set \(U\) agree, the functions agree almost everywhere for \(\mu|_U\).
Characteristic tests detect integrals on compact clopen subsets of \(U\).
On each such subset, `ae_eq_of_setIntegral_compactClopen` gives
almost-everywhere equality for the restricted measure. A countable cover
by these subsets gives the equality on \(U\).

For `WeightedDensityRepresentativeStatement` the space \(X\) is
σ-compact, locally compact and Hausdorff, with its Borel measurable
structure. Fix a measure \(\mu\), a real weight \(w\) and a complex
function \(\theta\) on \(X\). Assume that \(\|\theta\|w\) has an essential
upper bound for \(\mu|_K\) on every compact set \(K\). The conclusion gives
a single representative \(\Theta=\theta\) almost everywhere for \(\mu\)
with pointwise upper bounds on all compact sets.
The proof `exists_weightedDensityRepresentative` chooses a compact exhaustion
whose members eventually contain each compact set. Almost every point
satisfies every bound that applies to it along the exhaustion. Set the
representative equal to zero at the remaining points. On any compact set,
the bound for one exhaustion member, enlarged to be nonnegative, bounds
the resulting representative everywhere.

The first result is a consequence of uniqueness of integrable densities on
the compact clopen basis. The second uses countable exhaustion to pass from
measure bounds to the pointwise density convention in Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups*, AMS, 1999,
Theorem 6.1, printed p. 38.
