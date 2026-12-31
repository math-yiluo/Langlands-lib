# Reading singular geometric values from weighted regular sums

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.11, pp. 489–490, compare two expressions for a
fixed test. Each has one local representative giving both its nearby
regular values and its evaluations on geometric distributions over
the chosen semisimple class. The four formulas on p. 490 give the
motivation for `kRepresents` in `KRealExtension`. Here we derive a
Taylor coefficient formula for such evaluations on a real \(K\)-space.

Take a family of loci \(O_j\) in the space of points, fix \(j\), and
write \(I(C)\) for the invariant orbital quotient. For each \(t\) let
\(w_t\) have finite support on the strongly regular indices. Define
\[
  W_t(v)=\sum_{p\in\operatorname{supp} w_t}w_t(p)v(p).
\]
Neither the weights nor their supports need to be locally constant.
`kOrbitalApproach` requires a compact set \(S_i\) over \(O_j\) in
each component \(i\). Every neighborhood of \(S_i\) must contain all
the active points in that component for sufficiently small positive
\(t\). Every point obtained from \(S_i\) by closing the relation between
a regular element and its rational orbit must also be over \(O_j\).
Here *over* refers to the inverse image by semisimple part.

`KOrbitalTaylorPassageStatement` assumes finite-dimensional chart
models, `OrbitRepresentatives` over \(O_j\) in every component, and
the following smoothness hypothesis. For every quotient test \(f\),
the sum \(W_t(p\mapsto I_p(f))\) agrees for small positive \(t\) with
a scalar function smooth at zero. Here \(I_p\) denotes regular orbital
evaluation. Such an extension is called `kOrbitalExpansion` for the
given regular values.

There is a unique sequence \(D_n\) of geometric distributions over
\(O_j\) satisfying `kTaylorEvaluation`. On \(f\), \(D_n(f)\) is the
order \(n\) Taylor coefficient at zero of any such extension. If
`kRepresents C O v F` holds, \(W_t(v)\) also has a smooth extension
\(g\) at zero and for any such extension
\[
  F(\iota_j(D_n\otimes m))
  =m(\mathrm{vector}(C))\,g^{(n)}(0)/n!.
\]
Here \(\iota_j\) is the measured inclusion `kGeomInclude` into the
family of geometric distributions and \(m\) is any dual measure.
Two locally represented expressions with equal sums for all sufficiently
small positive \(t\) therefore agree on these inputs.

This criterion applies to individual weighted sums and their Taylor
coefficients. It supplies neither the weighted local representatives
nor the regular identity. It makes no spanning assumption or conclusion
about the sequence \(D_n\).
