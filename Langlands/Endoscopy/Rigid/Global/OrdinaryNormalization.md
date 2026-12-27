# The ordinary square in global rigid torus duality

This is the left half of the first diagram in Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
Theorem 3.7.3. The ordinary map in that square is induced by the
Tate–Nakayama cup of §3.1, in degree one.

For a torus $S$ use the identity quotient to form the ordinary lattice
term. The inner lattice is then the whole lattice, by `ordinary_inner`.
Thus the support condition modulo the inner lattice is automatic. At an
admissible level `Index.relations_eq` identifies the relations with
augmentation on degree-zero divisors. Given a degree-zero divisor of norm
zero at a splitting level, `ordinaryDivisor` uses `Index.torsion_of_norm_zero`
with multiple one and transports the resulting class to the absolute model.

`exists_ordinaryDivisor` proves that every absolute torsion class for $S$
is obtained this way when an admissible tower is given. A finite splitting
index yields a splitting tail. Descent along that tail supplies a finite
class, whose representative has norm zero because the cocharacter lattice
is torsion-free.

`IsOrdinaryTate` prescribes the values of an additive equivalence from this
ordinary group to continuous Galois $H^1$ with coefficients in the geometric
points of $S$. For every admissible splitting level and every fundamental
Tate cocycle it requires the value `TateCocycle.ordinaryCup` computed on
the finite representative. `IsOrdinaryTate.unique` proves uniqueness given
an admissible tower and compatibility of the infinite components at
admissible levels. The latter ensures the requisite fundamental cocycle
exists at the level of each representative.

For a torus pair with quotient $q:S\to\bar S$, `ordinaryToRigid` is induced
by $q_*$ on cocharacters. `TorusFamily.Ordinary` requires a normalized
ordinary equivalence for each pair and equality between the two routes
on every ordinary class. One applies `ordinaryToRigid` and the rigid
isomorphism, or the ordinary equivalence and inflation to the gerbe.
Existence of these equivalences is a separate assertion.
