# Proof of the two spectral partitions

`adelicDecomposition` proves `AdelicDecompositionStatement`, the formal
partition and the corresponding trace sums from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.3,
pp. 1207–1208. The twisted trace uses left Haar measure on the full
adelic group, and the outside Hecke action gives the level mass one.

## The two sums of coefficients

For each \(i\) the first sum has the single possible term at \(\nu_i\).
For the second sum fix \(\nu\). If \(i\) has nonzero coefficient in
\(\pi_\nu\), then it is unramified outside \(V\) by hypothesis and
there is a spherical character \(c^V\) there. To prove uniqueness, take
a nonzero fixed vector. The equality `away_eq` for levels puts it in
the fixed space used for the Hecke action. Two character values at the
same algebra element act by the same scalar on that vector, and hence
are equal. This gives a single possible term in the second sum as well.
`Pi.hasSum` assembles the identities coordinate by coordinate.

Every part has support contained in the original support, so inherits
the Hermitian condition, the real bounds and all three finiteness
conditions. Its support lies over a single infinitesimal character.
Hence at every other infinitesimal character its grouped trace is zero.
This proves the absolute convergence condition for the part and computes
its trace by a single sum over \(i\).

## The sums of traces

Take \(f\) in the specified global compact types \(\mathcal K\). The
finite set \(t\) of indices in \(\pi_\nu^{\mathcal K}\) works for every
spherical character at once. Indeed if the \(i\)-th term in the trace of
\(\pi_\nu\) is nonzero, then \(f\) itself witnesses visibility. Outside
\(t\) the term is zero and restriction to any \(c^V\) keeps it zero.
Consequently the sum for \(\pi_\nu\) equals the sum for
\(\pi_\nu^{\mathcal K}\), and the set of nonzero trace terms indexed by
\(c^V\) is contained in a finite union of subsingletons, one per \(i\in t\).

Multiply the second coefficient identity at \(i\) by \(\Theta_i(f)\)
and add over \(t\) using `hasSum_sum`. This gives the trace identity at
fixed \(\nu\). Finally the original absolute summability in X.5.3(v)
gives the outer sum of the grouped traces. This argument never
interchanges two infinite summations.
