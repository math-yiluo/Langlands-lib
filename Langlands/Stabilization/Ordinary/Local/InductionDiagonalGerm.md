# Parabolic induction of the ordinary Shalika projection

`InductionDiagonalGermStatement` concerns a Levi inclusion $R\subset M$ in the local orbital quotient formalism over a nonarchimedean local field of characteristic zero. Fix germ centres $A$ in $R$ and $D$ in $M$. Each comes with a stable class parameter, a nonempty semisimple fibre with orbit representatives and finite dimensionality of the space of local tests. Assume the Levi map carries the semisimple fibre of $A$ into that of $D$ (`D.Contains U A`). Let $c$ be a map on orbital quotients represented on raw tests by the normalized constant term for this inclusion (`NormalizedTerm`). Write $i=c^*$.

* On a regular index of $R$ in the Levi chart that is regular in $M$, $i$ sends evaluation to evaluation at its ambient image.
* The image under $i$ of a geometric distribution over $A$ lies over $D$.
* For all distributions $\delta$ sufficiently near $A$ in `nearClasses`, the ordinary Shalika projections satisfy
  $$ i(A.\mathrm{ordinary}\,\delta)=D.\mathrm{ordinary}(i\delta). $$
  This is an equality of distributions, with one neighbourhood for all tests. The filter uses support in neighbourhoods of the parameter value of $A$.

This is an auxiliary result for the induced case of germ comparison. Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.11–12, pp. 274–275, compare expansions after induction, as used in III.8.5, p. 421. Arthur, *A stable trace formula III*, §3, pp. 31 and 34, uses the ordinary diagonal germ in (3.4) and descent on induced inputs. The formulation here isolates the ordinary projection by localization and uniqueness. Weighted and endoscopic descent identities are separate inputs to the comparison.
