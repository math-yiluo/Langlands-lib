# The regrouping step for the stable expansion

`StableExpansionStatement` is the implication used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.7(i)–(ii),
pp. 289–292. It combines expansions and transfer identities for a fixed
stable input $\delta$ and ambient test $f$. Use the Haar coordinates of
`Sigma` and a common system of scaled root coordinates with denominator
$N>0$. All tests at a Levi use the same sign convention as its ordinary
expansion. A sign $(-1)^{n_L}$ from the signed inversion can be included
in both evaluating functionals and in the corresponding smaller terms.

Write $P$ for the ordinary weighted map, $Q_i$ for a smaller stable map,
$\gamma(a)$ for the input along the split component (intended to be
$a\delta$), and $f_i$ for the transfer of $f$. The ambient index set
omits the identity. `stableWeighted` evaluates the difference in (1),
$$
 P(\gamma(a))(f)-\sum_i i_M(G,G'_i) Q_i(\gamma(a))(f_i).
$$
For each Levi $l$, including the ambient $G$, use `StableRow` with
ordinary and stable quotient functionals $w_l,v_l$. The images of the
ambient parameters at $l$ are $\pi_l(i)$, with `none` denoting the
identity. No parameter projects to the identity at $G$.

## Inputs to the calculation

* Assume the ordinary expansion (2) evaluated by $w_l$ on $\rho^l_J$.
  For each elliptic ambient parameter assume the smaller expansion on
  the transferred test, with individual germ terms $X_{ilJ}$ indexed by
  the classes of its elliptic projections. Both expansions supply actual
  representatives equivalent in the power-saving sense of `LogGerm`
  for the same roots $S$ and radius $d$.
* The intermediate elliptic center indices are nonzero. Each contributing
  set of lattice classes is contained in the corresponding ordinary set.
  In (3) the sum over the fibre of a nonidentity elliptic parameter is
  assumed to be $w_l$ evaluated on the smaller projected coefficient.
  This is where the argument uses transfer commuting with induction,
  the comparison for larger Levi spaces and unweighted transfer at $G$.
* On each proper Levi assume a stable lift $\tau_{lJ}$ of $\sigma^l_J(\delta)$
  and the defining stable evaluation rule. The value of $v_l$ on that lift
  equals the ordinary evaluation of its image minus the sum over the
  identity fibre. This also covers (6) at the initial Levi.

## Conclusions

There is a representative equivalent to the stable weighted expression
whose germ is
$$
 \sum_J w_G(\sigma^G_J(\delta))+
 \sum_{l\ne G}\sum_J v_l(\tau_{lJ}).
$$
If there is also a stable lift at $G$ with $v_G$ the restriction of $w_G$,
the same germ is $\sum_l\sum_J v_l(\tau_{lJ})$. The sums use the ordinary
classes of each Levi. Each displayed functional acts on the second tensor
factor. The computation works for arbitrary paths and linear maps satisfying
the inputs. It does not construct the group integrals or prove the smaller
expansions, transfer identities or stability of the coefficients.
