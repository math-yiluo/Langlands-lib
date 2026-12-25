# Extending periodic orbits and computing first cohomology

`periodicActionH1` proves `PeriodicActionH1Statement`, the procyclic
calculation for locally constant cocycles used with the Picard quotient
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4.

For an element \(x\) of period \(n>0\), use the quotient onto
\(\mathbb Z/n\) sending the specified generator \(F\) to \(1\).
If \(g\) maps to \(r\), set \(c_x(g)=s^r(x)\) using the standard
representative. This orbit map is locally constant and satisfies
\(c_x(F^m)=s^m(x)\) for every nonnegative \(m\).

The nonnegative powers are dense by compactness and the generator
hypothesis. First compare locally constant functions of \(h\) to get
\(c_x(F^m h)=s^m(c_x(h))\). Applying density in the first argument
gives \(c_x(gh)=c_{c_x(h)}(g)\). Preservation of multiplication and
of the identity element follows by the same density argument. Any other
extension has the same orbit maps on all powers, hence everywhere.

For cohomology, use `isFrobeniusLift_of_degree` for the identity
homomorphism, whose kernel is trivial. Apply `unramifiedComparison` with
this kernel as inertia. All points are invariant and the map from
invariants is the subgroup inclusion. Take the identity for the second
map of coefficients, so the Lang equation on its kernel has the solution
\(1\). Taking the trivial cochain in the comparison formula gives
evaluation at \(F\). Every class has a locally constant representative,
so this formula determines the resulting isomorphism.
