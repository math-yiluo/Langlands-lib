# Fourier inversion on the twisted torus orbital quotient

`transfer` proves `TransferStatement` from [Inversion](Inversion.md) for the
split torus twisted by inversion. This is the specialization of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.11(i), pp. 95–96, to the specified `diagram` and `rows`.
Write $A=F^\times/(F^\times)^2$ additively. By [the orbital calculation](InversionOrbit.md),
$A$ has a nonzero element. A complex character separates it from $0$, so
there are at least two distinct data.

`values` identifies the source quotient with $\mathbb C^A$ by evaluation of
the normalized orbital integrals. The evaluations separate classes by
`orbitalQuotient`, and the test functions constructed in `orbit` realize
every vector. On each stable side `pointEquiv` identifies $\mathbb C$ with
the quotient by taking the class of a scalar. Evaluation at the unique
point recovers that scalar.

For every finite abelian group $A$, `synthesis` uses the complex character
basis on $\widehat A$, indexed by $A$ via the double dual equivalence.
Expanding in this basis gives

$$
v\longmapsto\left(\chi\longmapsto\sum_{a\in A}v(a)\chi(a)\right).
$$

`transform` composes the orbital coordinates, this basis isomorphism,
multiplication by the nonzero scalar $\sqrt{|2|_F}/2$, and the stable
quotient maps. `transform_transfers` expands the finitely supported
matching rows and verifies the coefficient of each orbital integral using
$[\operatorname{rep}(a)]=a$. Explicitly, with $r=\sqrt{|2|_F}$ and the
given Haar measure $dg$, the stable value is

$$
T([f])_\chi = \frac r2 \sum_{a\in A} \chi(a)
  \left(r\int_{F^\times} f(\operatorname{rep}(a)/x^2)\,dg(x)\right).
$$

The inner $r$ belongs to `orbital` and the outer $r$ to `rows`, as in
I.2.4, pp. 34–35. The divisor $2$ is the rational component index computed
by `centralizer_card`. Both factors of $r$ remain in the formula in
residue characteristic two.

These rows determine the value at the unique
stable point for every datum and every source test. Since each source
class has a representative, this proves uniqueness (`transform_unique`).

The linear equivalence gives injectivity and surjectivity. In this
specialization of MW I.4.11(i) the automorphism actions are trivial and
there are no proper Levi indices. Every elliptic family therefore lifts
to itself as a simultaneous family (`projected_eq_top`). The source and
target cuspidal subspaces are the whole spaces, since the defining
intersections of kernels are empty intersections. Surjectivity gives
both the simultaneous and the cuspidal image equalities.
