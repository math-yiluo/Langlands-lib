# Supports from the closure of the orbit relation

In Mœglin–Waldspurger, vol. 1, I.5.2, pp. 120–123, one studies distributions
on the archimedean quotient with a condition on the semisimple parts of
points of their support. The following support bound for coefficients of
regular orbital integrals uses only the topology of the orbits and compactness
of the projected test support. The bound also applies to the stable sum with
auxiliary data.

Let $U\subset B\times B$ relate the base point of a regular row to the
points seen by the integrand. For $s\subset B$, `ArchTest.orbitLimits`
is the set

$$
  C_U(s)=\{b\in B:\ \exists a\in s,\ (a,b)\in\overline U\}.
$$

Both coordinates can vary in the closure. For compact $s$ this set is closed
by the tube lemma. If a continuous map $\tau$ into a Hausdorff space agrees
on related points, it agrees on the closure by closedness of the diagonal.
Thus `orbitLimits_subset` gives $C_U(s)\subseteq\tau^{-1}(\tau(s))$.

For tests upstairs with projection $p$, `Space.OnRelation` requires the row
at base $a$ to vanish whenever the test vanishes at every $x$ with
$(a,p(x))\in U$. Suppose the closed support of $f$ misses $p^{-1}(C_U(s))$.
Then $s\times p(\operatorname{tsupp} f)$ misses $\overline U$. Both factors
are compact, so the tube lemma gives a neighborhood of $s$ whose product
with the projected support still misses $U$. This proves `OnRelation.avoids`.
Consequently, for a ray with base tending to $s$, `OnRelation.over` proves
eventual vanishing on every such test. By `ArchOrbital.Ray.supported` this
bounds the support of every Taylor coefficient.

`ArchIntegrals.invariant_over` uses the relation between a regular point and
its rational twisted conjugates. The normalized integral vanishes when the
integrand does. For `stable_over`, the first point is the projection of a
regular lift. The second point is the projection of a rational twisted
conjugate of any geometrically conjugate regular lift. Each summand in the
stable sum therefore satisfies the required vanishing. Compactness of the
projected support follows from `aux_compactImage`.

The conclusions apply to rays with the smoothness and continuity in
`ArchOrbital.Ray`. Identifying the bound with a condition on semisimple
parts requires a further inclusion of $C_U(s)$ in the prescribed set.
Finite orbit support is a separate condition in `ArchOrbital.geomAt`.
