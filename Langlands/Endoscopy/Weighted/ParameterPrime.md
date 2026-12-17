# Prime exclusions for the toral parameter comparison

Let $d_1,d_2$ be the indices of the intersection of the two character
lattices in the common rational space, and $W_1,W_2$ the absolute Weyl
groups. Put
$$
 N=2d_1d_2 |W_1| |W_2|.
$$
`ParameterPrimeStatement` asserts that $N>0$ and gives the following
consequences of $p\nmid N$ for a local field $F$ with residue coordinates
in $k$ of characteristic $p$ and a tame frame $E$.

* The lattice indices satisfy `GoodPrime` for the actual residue field.
  Both Weyl orders are prime to $p$.
* The two indices, $2$ and the Weyl orders are units in $F$, its tame
  field, its separable closure and $\bar k$. Moreover every integer
  $n\geq 0$ prime to $p$ has order zero in $F$.
* There is a bijection $\sigma$ from the second signed roots to the first
  and positive rational scales $q_j$ with
  $\psi^*\alpha_j=q_j\alpha_{\sigma(j)}$. Both numerator and denominator
  are prime to $p$. Their quotient in $F$ has order zero, and for every
  vector over the separable closure
  $$
    (JX)(\alpha_j)=q_j X(\alpha_{\sigma(j)}).
  $$
  `rootMultiplier` evaluates the quotient of the two integers separately,
  which also works in equal positive characteristic.

This is a sufficient exclusion for parameter transport. The analytic
comparison of integrals can require additional bounds. The factor $2$
controls reflections and the two divisibilities in
`Langlands.Ngo.Nonstandard.RootScaleBounds`. The Weyl orders enter the
regular stabilizer and inertia arguments. The scale calculation gives
the valuation form of the unit comparison used after Definition 17.4 in
C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
pp. 172–173 (`halleck-dube-2611-26750-v1`, SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).
For the related full parameter domain and unit requirement see J.-L.
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §3.7,
pp. 139–141 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
