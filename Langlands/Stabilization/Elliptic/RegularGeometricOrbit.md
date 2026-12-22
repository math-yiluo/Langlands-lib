# The reduced closed subscheme of a strongly regular geometric class

`RegularGeometricOrbitStatement` takes a number field $F$, connected reductive
$F$-groups $J$ and $G$ with $G$ affine and locally of finite type, an inner
identification $e$ from $J$ to $G$, and a strongly regular elliptic stable
class $z$ in $J$. As in [RegularOrbitFiniteness](RegularOrbitFiniteness.md),
$e.\mathrm{point}(z)$ is the image under the geometric isomorphism of the
chosen $F$-rational representative of $z$.

There is a reduced $F$-scheme $O$ with a closed immersion $i:O\to G$ such
that a point $x\in G(\bar F)$ factors through $i$ exactly when it is
conjugate to $e.\mathrm{point}(z)$ by an element of $G(\bar F)$. The test
field in this assertion is the specified algebraic closure of $F$. The
statement makes no assumption that $O$ has a rational point over $F$.

This is an internal geometric step toward studying the adelic orbits in
[RegularAdelicOrbitClosed](RegularAdelicOrbitClosed.md) and
[AdelicClassCompactFiniteness](AdelicClassCompactFiniteness.md). Its origin
is the closed orbit theorem for points fixed by a maximal torus,
`TorusFixedOrbit.exists_isClosed_orbit_of_torus` in
[ToralOrbitZariski](../../Endoscopy/Weighted/ToralOrbitZariski.md).
The representative belongs to a maximal torus. Its geometric orbit transfers
under the isomorphism of the two groups over $\bar F$, and the inner twisting
condition preserves this orbit under Galois conjugation. This permits descent
of the closed set to $F$ and the use of the reduced induced subscheme.
