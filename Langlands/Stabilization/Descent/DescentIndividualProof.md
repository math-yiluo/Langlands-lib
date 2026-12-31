# Proof of the individual transfer comparison

For a triple $t$ over $h$, write $r_1,r_2$ for `r.first` and `r.second`
in the nonstandard row. `unweight` separates the coefficient from the
test transfer. In the principal case these are one and the identity.
`factors_eval` identifies the Weyl orders and inserts the two scalar
formulas in `Factors`. In particular, the transferred evaluation has
the **reciprocal** chamber stabilizer order by hypothesis. The stabilizer
is finite and contains the identity, so its order cancels against the
one in the source weight. Cancelling the nonzero Tamagawa number of
the endoscopic group then gives

$$
  \operatorname{contribution}(t)(f) = C |W^{\bar H}| r_2,
  \qquad C=\texttt{Tamagawa.descentConstant}(\det,\tau,v,n,k).
$$

`descentIndividual` applies `NonstandardSubstitutionStatement` to the
singleton family with this row. The strict bound and `Below` give
$r_2=r_1$.

`product_sum` identifies a relevant profile with a tuple of relevant
local double classes. It distributes the product of local sums over
these tuples, commutes that sum with the finite sum of products, and
separates the local weights from the regular evaluations. In
`DescentIndividual.germ_sum` this calculation shows that the first
stable test and the weighted sum of pulled tests have equal regular
evaluations on the specified germ. Their difference therefore belongs
to `vanishing`, which the distribution in `Product.Laws` annihilates.
Its pullback identity gives

$$
  r_1=\tau(\bar H)^{-1}\sum_x c[x]\,\delta_{j(x)}[x]\,
      S_{\rm unip}^{\bar H}(f[x]).
$$

This lemma uses the product laws alone. Substituting in the contribution
and grouping $\tau(\bar H)^{-1}|W^{\bar H}|$ as `Occurrence.factor`
proves `Torus.Individual`.

This argument implements the cancellations on p. 830, the substitution
of VII.5.9(1) and the evaluation on pp. 831–832 of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2. The local
expansions, coefficient formulas and induction hypothesis are explicit
in `DescentIndividualStatement`.
