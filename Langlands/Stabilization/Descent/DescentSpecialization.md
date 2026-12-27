# Evaluation at the completed auxiliary element

`DescentSpecializationStatement` connects the two calculations in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.10, pp. 868–871, and VII.7.2, p. 873. Its component inputs are `DescentGermStatement` for the local constants of VII.5.7 and `DescentLimitStatement` for the global quotient.

For a number field and its places the local groups form a restricted product with respect to the indicated subgroups. `Outside` means that a family equals one at each selected place and at all but finitely many places. This models the completion by one of $u$ and $h[d]$ from the auxiliary set. The character $\omega$ of the restricted product induces the local values $\chi_v=\omega(\mathrm{mulSingle}_v(u_v h_v))$. The first assertion evaluates their product outside $V$ as $\omega(uh)$. The local groups can be noncommutative.

`Arguments` maps one nontrivial perturbation into the local regular arguments for each place in $V$. Its ratio is the product of the twisted factors divided by the corresponding descended factors. `Arguments.Comparison` requires a realization of the comparison in VII.6.10 on precisely this family, with the outside values given by $\chi_v$. It includes the pairing compatibility, lifted representatives, limits of the two pairing terms and the eventual product identity for each allowed choice outside $V$.

For the given local laws with constants $\delta_v$, the statement concludes that the ratio tends to $\prod_{v\in V}\delta_v$ and that this product equals $\omega(uh)$. The perturbation and comparison data and the two underlying statements are hypotheses. This evaluates the new constants in VII.7.2 for each index admitting such data.
