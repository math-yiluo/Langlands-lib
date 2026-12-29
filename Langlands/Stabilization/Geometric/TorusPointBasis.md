# Point evaluation bases for the orbital part of a torus

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 39–41, (3.10)–(3.12′), evaluates functions on a Levi in invariant and
stable coordinates. This construction specializes the orbital coordinates
of `DistributionBasis` to a torus with a single global component. It uses
the given central character and the central height domain. The dual spaces
constructed here contain just the orbital lines. No assertion about
spanning transverse derivatives is intended.

Let $T$ be geometric tests. `Detects T` means that for each point $x$ of
the height domain some $f$ in $T$ satisfies $f(x)\ne0$. The test can
depend on $x$. Under this condition `TorusPointBasis.basis` supplies both
coordinate systems. Its orbital indexing is surjective, its stable kernel
is zero, it satisfies `StableSpan`, and `normalized` gives a regular
normalization. Conversely, `detects_of_normalization` shows that existence
of a regular normalization for **any** distribution basis on the same
tests implies `Detects T`.

## Construction and proof

All points are semisimple, so uniqueness of the semisimple part gives
`semisimple_val`. If two classes have the same block, there are geometrically
conjugate lifts. They are stably related using the identity central shift.
On this torus they belong to the same ordinary orbit modulo the centre.
Every semisimple class in turn defines an orbital class by taking the
unipotent part to be one. This proves the equivalence `parts`.

Choose a point in each orbit. Its evaluation is nonzero by `Detects`.
Transport the unit basis of the scalars to the line spanned by this
evaluation. A test whose support misses the orbit vanishes at the point,
since its nonzero locus lies in its closure. The singleton orbit thus
witnesses both support conditions. Using this line basis for both families
gives the singleton coefficient one for `transfer` and `inverse`.
All the endoscopic labels are stable for the zero kernel, so the spanning
condition follows from the basis property.

Central equivariance compares the chosen evaluation with evaluation at
any other point in the orbit by a unit independent of the test. This is
`TorusValues`, which gives the regular normalization by
`torus_normalization_iff`. Conversely, the ratio theorem for a normalized
basis would force an orbital basis vector to vanish if all tests vanished
at the corresponding point. This contradicts linear independence.
