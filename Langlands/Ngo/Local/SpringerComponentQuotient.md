# Projectivity when lattice translations separate components

`SpringerComponentQuotientStatement` gives a sufficient condition for the
projectivity conclusion in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 3.4.1, p. 43. For the base hypotheses see §1.1, p. 8,
and the opening of §3, p. 38.

Let $K$ be an algebraic closure of the finite field $k$. Fix a split
pinning, a Springer comparison, and a disc parameter over $K$ which is
regular semisimple on the punctured disc. Assume `GoodCharacteristic`,
so the characteristic of $k$ exceeds twice the Coxeter bound. Take a
finite type presentation of the Picard functor and a projective
presentation of the affine Springer fibre. Let the finitely generated
torsion-free abelian group $\Lambda$ lift the Picard component group
modulo torsion as in `IsComponentLift`. Fix a scheme reduction $X$ of
the fibre and a compatible discrete lattice action on $X$.

Suppose that for every $x\in X(K)$ and every $i\in\Lambda$ the underlying
points of $ix$ and $x$ lie in the same connected component of $X$ only if
$i=1$. Then the fppf action quotient is represented by a reduced projective
$K$-scheme $Y$. The quotient map $X\to Y$ is étale and surjective and
admits a section which is both an open and a closed immersion.

The extra hypothesis concerns components of the **Springer fibre**. It
allows one to select whole components as representatives. The statement
makes no assertion that every lift of Picard components has this property.
