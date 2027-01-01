# The component factor at the split projective involution

`PGL2RegressionStatement` compares the following explicit specializations of
Mœglin–Waldspurger, vol. 2. The inputs are the field calculation, character
calculation, product germ and scalar unfolding. All evaluations use the tests
chosen together by `PGL2GermStatement`. Existence of character coordinates and
compatible measures is included. The result is independent of any general
descent theorem. Interpreting these evaluations in an abstract system of
geometric coefficients requires that system to realize the indicated tests,
measures, levels and coefficient definitions.

## Regular germ and rational index

Write $J$ for `orbital h m`. It is positive. The germ uses
$A_t=tI+M$ at every place in $V=\{\infty\}\cup S$, where $2\in S$.
One may enlarge $S$ arbitrarily, in particular to contain all places required
by VI.1.1 (p. 592) and the scalar extension. Outside $V$, the standard matrix
$M$ is integral with determinant one, $\mathbb Q(i)$ is unramified there,
and the ordinary roots at $[M]$ have value $-1$, distinct from one on
reduction. These are the tests of VII.1.6 (pp. 760–761) for the standard
levels. The assertion here varies the finite product, without encoding a
choice of global levels.

In the punctured chart the connected centralizer is the whole centralizer
and the stable orbit contains just one rational orbit locally. The chart
approaches the involution through such points simultaneously at every place.
With the convention of vol. 1, I.2.4 (p. 34), the discriminant factor is
$|4/(1+t^2)|_v^{1/2}$. At zero its product is $2\cdot 1/2=1$.
Hence `atIdentity`, the limit of the regular product, is $J$. This is the
regular matching used in I.4.8–9 and VII.3.2 (pp. 788–789). The torus
variable is $[A_tM^{-1}]$ and tends to the identity. The ordinary real test
is on the split component, with zero extension if the real space has other
components. No component average is inserted in the neutral quotient.

For $Z=Z_G([M])$ and $T=Z^0$, the rational reflection represents the second
coset over both $\mathbb Q$ and its algebraic closure. Thus the rational
index and the order of `FixedCosets` are separately two. The first enters
VI.2.3(7) (p. 626). Its integral is over $T(\mathbb Q_V)\backslash G(\mathbb Q_V)$.
VI.2.2 (p. 624) evaluates the torus unipotent term by multiplying the value
at one by the torus volume. Consequently `rationalValue` is
$[Z(\mathbb Q):T(\mathbb Q)]^{-1}\tau(T)J=J$. There is one global rational
class in the stable orbit, by the torus condition of I.4.4 (st1). This is
the sole class entering VII.1.9. The separate endoscopic calculation concerns
the absence of lower terms in VII.1.10.

## Scalar extension and heights

The Tamagawa conventions of VII.4.1–2 (pp. 795–798) allow compatible scalar
quotients for both $\mathrm{GL}_2$ and its commutant $U$ of $M$. The same
scalar Haar in numerator and denominator leaves the neutral quotient
$U\backslash\mathrm{GL}_2$. The test allows any compatible local choices,
including those arising from this convention. The scalar, general linear and
restriction of scalars Tamagawa numbers are all one. The split height is
normalized on the scalar group by a lattice of covolume one. The generator
on the matrix group is determinant, and its restriction to $U$ is the norm.
Both have value $c^2$ on the scalar $c$. Thus in this common coordinate each
upstairs lattice is $\tfrac12\mathbb Z$, with fundamental interval
$(0,1/2]$. The statement includes the height, lattice and interval
calculation. By VII.4.1(3), $\tau'(\mathbb G_m)=1$ and
$\tau'(\mathrm{GL}_2)=\tau'(U)=2$. There is no split height correction
downstairs, where $\tau(G)=\tau(T)=2$.

VII.1.11(2) (p. 771) in these coordinates gives `viaFibre`.
The commutant upstairs is connected. Its unipotent volume multiplies the
sum over positive rational lifts. This yields
$\tau'(\mathbb G_m)^{-1}\tau'(U)(J/2)=J$.
The reflection that accounts for the second rational coset downstairs
also conjugates $M$ to $-M$ upstairs. The order of `Signs` is therefore two.

## Two printed expressions

The same torus coefficient at the regular limit gives the common value
$B=\tau(G)\tau(T)^{-1}(\tau(T)J)=2J$. The displayed definition on p. 789
uses the order of the fixed components as a multiplier. Page 828 uses its
inverse for the lifted centralizer, where the order is one, together with
the reciprocal order of the scalar stabilizer. Pages 829–830 identify the
combined order with the fixed component count downstairs.

| Expression | Specialization | Result |
| --- | --- | --- |
| `page789` | $2B$ | $4J$ |
| `page828` | $\tau'(\mathbb G_m)^{-1}\lvert\mathrm{Fix}(X_1)\rvert^{-1}\tau'(\mathrm{GL}_2)\tau'(U)^{-1}(\tau'(U)J)$ | $J$ |
| `page830` | $2^{-1}B$ | $J$ |

Here `page830` writes the inverse order in torus coordinates before passing
to the simply connected derived group. For a torus the latter is trivial,
so the normalized remaining value is $J$. Strict positivity forces the
unique coefficient of $B$ matching VI.2.3(7) to be $1/2$. This comparison
keeps the two conventions separate and concerns this example only.
