# Rational unitary charts in the signed basis

Let $E/F$ be a quadratic extension in a tower of p-adic fields in the same
universe. Use the nonidentity automorphism `QuasiSplitUnitary.conjugation`
and the signed antidiagonal form of `UnitaryJacquetCell`. The two values
of `SplitBC.Family` select sizes $2n$ and $2n+1$ respectively. Here they
specify the indexing of the unitary matrices.

`chart` takes the connected reductive group of `SignedUnitary`, choosing an
$F$-basis of the matrix algebra over $E$ to present its equations. Its
maximal split torus has rank $n$ by the split torus rank formula. The
weights $d-1-2i$ in size $d$ give the generic cocharacter. `realization`
uses `SignedUnitary.rationalEquiv` and the module topology of the p-adic
tower to identify its rational points homeomorphically with the matrix
group `points F E b n`.

For any set of cuts, `flagHom` uses the negative of the increasing
self-dual block label. The regular weights strictly decrease, so the
coarsening criterion gives inclusion of the minimal parabolic.
`flag_membership` specializes the three dynamic subgroup tests of
`UnitaryDynamicFlags` to the matrix parabolic, its block diagonal Levi and
its upper block unitriangular radical. The flag stabilizer criterion then
gives `mem_flag_iff`. Finally `flag_eval` evaluates the cocharacter at a
ground-field unit, keeping the scalar extension to $E$ explicit.
