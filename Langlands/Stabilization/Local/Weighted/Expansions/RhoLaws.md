# Laws of the orbital coefficients

`RhoLawsStatement` collects three consequences of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.1–2,
printed pp. 279–282. The assertions use the fixed Haar measures, orbital
basis and explicit basis weights of `Rho`.

* `RhoEvaluationStatement` gives the tensor in (5) on each generator
  $B_i$, including membership of its scalar class sum in $U_J$. On a
  test $f$ the tensor contracts to the germ of the class sum multiplied
  by $B_i(r(f))$. For the inverse expression (3) this evaluation includes
  the factor $(-1)^n$.
* `RhoClassProjectionStatement` gives the projection in II.3.2(i),
  p. 280, under the restriction-image inclusion of p. 279 and equality
  of weights on all bases in $J$. The latter is the input needed
  from the comparison invoked after (5). Write $r'$ for the restriction
  from the smaller system, with restricted roots $S\cap J$. If
  $\operatorname{im}r\subseteq\operatorname{im}r'$, the annihilator
  for $r'$ lies in the one for $r$. The two $U_J$ spaces coincide.
  Identifying them and projecting the distribution quotient carries
  the coefficient for $r'$ to that for $r$, in either sign convention.
* `RhoEmptyStatement` is the diagonal normalization (6) on p. 282.
  With identity restriction the annihilator is zero. When the empty
  basis has weight one, the rank-zero map sends $\gamma$ to
  $1\otimes\overline{\gamma}$.

These are consequences for the maps constructed from the basis sums.
The projection assertion leaves the comparison of restriction images
and orbit weights for a particular pair of groups as hypotheses.
