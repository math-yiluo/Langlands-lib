# Stable coefficient under restriction of roots

`StableRestrictionLaws` states the deduction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.1.2(i),
pp. 315–317, and its use for (ii) at a nonmaximal class. It works with the
comparison data of `StableRestriction`.

* For finite index sets with representatives as in `ClassFibres`, each fibre
  above a contributing parameter has cardinality $[Z_J:Z]$. The relative
  index uses the intersection with $Z_J$ if the two subgroups are given
  without an inclusion.
* For any two rows with the indicated comparison data, the projection takes
  active parameters to active parameters. At such a parameter the original
  endoscopic weight times the restriction factor equals the restricted
  endoscopic weight times $[Z_J:Z]^{-1}$.
* At any stable input $v$, projection of the restricted ordinary coefficient
  gives the original ordinary coefficient. If the smaller terms satisfy the
  induction comparison, then
  $$\sigma^G_J(v)=[Z_J:Z]^{-1}\,\pi\bigl(\sigma^{G_J}_J(v)\bigr),$$
  where $\pi$ is `StableRestriction.map`. If the restricted coefficient
  comes from the quotient of stable distributions, so does the original one.

This is a conditional restriction identity on a single class. The geometric
inputs to the comparison and the induction hypothesis on the smaller groups
remain separate. Applying the last implication at a nonmaximal class requires
the stable image assertion for the smaller group $G_J$.
