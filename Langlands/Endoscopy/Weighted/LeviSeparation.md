# Separating constants on a Levi center by one direction

`Unramified.LeviSeparationStatement` concerns the logarithmic germs of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.1, pp. 276–278 and II.4.6, pp. 306–307. It gives a variant of the
separation assertion for the range of the dimension bound of I.6.1, p. 157.
The argument via sums of coroots below is internal. It uses the number of
roots of the ambient arrangement in place of a table of highest roots.

## Statement

Let $C$ be a `LeviRootCoordinates` with ambient finite root set $R$ in a real
Euclidean space. Let $S$ be `C.characters`, the distinct nonzero integral
characters representing the orthogonal projections onto the base Levi flat
$U$. Let $F$ be a characteristic zero nonarchimedean local field of residue
characteristic $p>5$ with $|R|<p$. Then there are an integral direction $w$
in the torus coordinates and a nonzero integer $d$ such that

$$
  \alpha(w)=d m_\alpha,\qquad p\nmid m_\alpha \qquad (\alpha\in S).
$$

The common factor $d$ may be divisible by $p$. Moreover `SeparatesConstants F S`
holds. A constant agreeing near one in general position with a linear
combination of positive-length permitted products of root logarithms is zero.
The statement includes the empty character set. It assumes the size bound
on $R$ itself, before restriction to $U$.

## Reason for the bound

For a root $a$ with nonzero projection, form the set $B$ of roots of its
length and with its projection. Reflections in the roots cutting out $U$
permute $B$. Thus the sum of the coroots of $B$ lies in $U$. Pairing with
this sum is integral on every projected root. On the projection of $a$ the
value is positive, since the sum is $2|B|/\|a\|^2$ times that projection.
Each Cartan integer in the sum is at most two by equal lengths. As $B$ and
$-B$ are disjoint, the value is at most $2|B|\le |R|$.

These pairings therefore detect each nonzero restricted root modulo $p$.
A combination of the pairings avoids all their kernels modulo $p$ since
there are fewer than $p$ characters. Compose with the coordinate map of
$C$, take a rational linear retraction of the reals onto the rationals
fixing $1$, and clear denominators to obtain $w,d$.

The arc in `LogGermRigidity` for the single character $d$ on a one-dimensional
torus can now be mapped to the center along $w$. The unit powers
$|m_\alpha|$ preserve the root logarithm near one. Inversion only changes
the sign of the difference inside the absolute value. Along this arc the
positive-length products are polynomials in the arc index with zero constant
term, which explains the asserted separation.
