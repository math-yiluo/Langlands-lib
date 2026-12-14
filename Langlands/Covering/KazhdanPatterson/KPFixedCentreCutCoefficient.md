# Cutoff operators from full central averages

The geometric comparison uses full central averages, whereas the simple trace formula uses compact tests. This module derives the relation on the spectral side from `KPFixedCentreCutRange` and the Weil formula in `Langlands.Analysis.Local.QuotientMeasure`. The setting is the fixed central character in Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§8 and 18.

Let $R$ be a Hilbert space representation by bounded operators with continuous orbit maps on a second countable locally compact Hausdorff group $G$. Write $Z$ for the centre. Assume that $Z\cap\Gamma$ is discrete and acts trivially. For a test $t$ with compact representative $f$, cutoff $w$, central character $\omega$ and central measure $\mu$, put $P_t y=\operatorname{cutVector}(y)$.

`integral_cutVector` gives the action on any input $y$ as $\int_G f(g)R(g)P_t y\,dg$. The earlier factorization in `integral_eq_cutVector` has the averaging on the output. The proof exchanges the integrals over the compact supports of $f$ and $w$, using commutation with central operators.

For $v$ in the $\omega$ character space and a continuous linear functional $L$, `fullCoefficient` evaluates

$$
 t.\mathrm{full}(g)\,L(R(g)v)
$$

at a representative of a left central coset. For right-invariant central measure this equals the quotient average of $f(g)L(R(g)v)$ by `fullCoefficient_eq`, and `fullCoefficient_mk` gives the same formula for every representative. Given compatible quotient measure, `integral_fullCoefficient` proves integrability and computes the integral. Applying it with $v=P_t y$ gives `integral_cut_coefficient`, the integral formula for the matrix coefficient of the cutoff action.

Finally, `cutVector_eq` uses cutoff independence after pairing against arbitrary vectors. Thus for two-sided Haar measure on $G$ and Haar measure on $Z$, with both measures and the character held fixed, the full central average determines the entire cutoff operator. `integral_cut_eq_of_full_eq` chooses a common compatible quotient measure and compares all coefficients, allowing different cutoffs and compact representatives.
