# Why the quotient of root factors tends to one

`descentRoots` proves [DescentRootsStatement](DescentRoots.md), the root
calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.6.9 (4)–(5), pp. 859–861. The numerator belongs to $j'$
and the denominator to $j$. The proof uses the given orbit data, matching
identities and local limits after the changes outside $V$.

## Regular arguments

In `principal_limit`, `PrincipalLimits` supplies a principal idèle $b$ and
a finite set $S$ containing the places that control the character, the
nonunit places of $b$ and eventually all nonunit places of the variable
idèle. By `multiplicative_product` the value of the character is eventually
the product of its components over the infinite places and $S$. Take the
given limits in these two finite products. The resulting product is one by
`diagonal_multiplicative_product` applied to $b$.

## Cancellation on a single orbit

Write $u$ for the varying norm, $z$ for the norm at $\nu$, and $a$ for the
diagonal image of the element `R.a`. The minus argument satisfies $ma=u-1$.
In type two the plus argument also satisfies $p=u+1$, so the eventual
identities in the adèles give

$$
(mp)a=(u-1)(u+1)=u^2-1.
$$

The two tests in `ComparisonRoot.factor` determine whether to include
$\chi(m)$ and $\chi(p)$. For each test, `test_ratio` gives a quotient with
limit one if the tests agree or if the character value tends to one.
Agreement makes the quotient identically one, even if the individual
character values have no limit.

* For $z\ne 1$ the minus argument uses `principal_limit` at $(z-1)/a$.
  At $z=1$, `one_match` gives $s'=s$ in type one and `square_match` gives
  $(s')^2=s^2$ in type two. Each equality identifies the two minus tests.
* Type one omits both plus factors. In type two, `principal_limit` applies
  at $z+1$ for $z\ne -1$. At $z=-1$, `negative_match` gives $s'=s$ and
  hence the same plus test on both sides.

`orbit_limit` multiplies the two quotients. Finally `tendsto_finsetProd`
takes the product over the orbits, and `Finset.prod_div_distrib` identifies
it with the quotient in (4).
