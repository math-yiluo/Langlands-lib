# The positive product at the projective involution

`Langlands.Stabilization.Descent.pgl2Product` proves
[`PGL2ProductStatement`](PGL2Product.md) for a finite set $S$ of primes
containing $2$. The proof uses [the local germ](PGL2Germ.md) as a hypothesis.
The real factor is on the split component, and all products are taken before
division by the rational scalar stabilizer.

## Constructing the measures

In `measures_nonempty` the field $k$ has characteristic zero and is proper
as a metric space. This applies both to $\mathbb R$ and to each $\mathbb Q_p$.
The open embedding of $G=\mathrm{GL}_2(k)$ in the matrix space gives local
compactness and second countability. The centralizer $H$ of $M$ in $G$ is
closed. By `pgl2Involution` its matrices have the form
$\left(\begin{smallmatrix}a&-b\\ b&a\end{smallmatrix}\right)$.
Comparing the four entries of the products in both orders proves `upstairs_comm`, so
right translation on $H$ agrees with left translation by the same element.

Choose Haar measures $dc$ on $k^\times$, $dg$ on $G$ and $dt$ on $H$.
The preceding calculation gives right invariance of $dt$, and
`BaseChange.generalLinear_haar_rightInvariant` gives it for $dg$.
Thus `QuotientIntegration.compatibleMeasureExists` supplies a regular
measure $\nu$ on $H\backslash G$ with the Weil formula
$$
\int_G F(g)\,dg = \int_{H\backslash G}\int_H F(tg)\,dt\,d\nu(Hg)
$$
for continuous compactly supported $F$. Regularity gives finiteness on
compact sets, and `IsCompatible.isOpenPosMeasure` gives positivity on
nonempty open sets. This is the neutral quotient in the projective
coordinates. Choosing these data at each place gives `ProductMeasures S`.

## Two evaluations of one local value

Now take **any** such family of measures. At each place `local_values`
uses the three witnesses $(\varphi,f,J)$ chosen by `tests` from the local
germ for the given $dc$ and $\nu$. The identities on a neighbourhood of
zero hold at zero itself. Since $A_0=M$, the two identities become
$$
\int_{k^\times}\int_{H\backslash G}
  \varphi(cg^{-1}Mg)\,d\nu(Hg)\,dc
= J(0) =
\int_{H\backslash G} f([g^{-1}Mg])\,d\nu(Hg).
$$
Here $g$ is the representative `q.out` of the coset $q$, and $c$ acts by
the scalar matrix. In particular the outer integral uses the same $dc$ as
the scalar average defining $f$. The germ gives $J(0)>0$. Multiplication
over the places proves `unfolded = orbital` and strict positivity.

## The discriminant and the limit

At zero `rootD` equals $\sqrt{\lVert 4\rVert_k}=\lVert 2\rVert_k$.
Hence the given limit of $D^{1/2}(t)J(t)$ equals its value at zero,
which proves continuity there. In `two_product`, `Padic.norm_natCast_eq_one_iff`
gives $\lVert 2\rVert_p=1$ for every odd prime. Isolating $2\in S$ in the
finite product and using `Padic.norm_p` gives
$$
\lVert 2\rVert_\infty \prod_{p\in S}\lVert 2\rVert_p
= 2\cdot\tfrac12=1.
$$
Separating these factors from the local integrals gives `regular h m 0 = orbital h m`.
Composing local continuity at zero with the coordinate projections and
applying `tendsto_finsetProd` to the finite places proves continuity of the
whole product at zero. This yields the asserted limit on the product chart.
