# Localizing a Cartan term

The Weyl formula supplies an absolute bound with the integral of the norm of the orbital integrand. `integrable_cartanWeylTerm` shows that this bound implies integrability of the complex discriminant-weighted orbital integral for continuous tests on a connected group. Commutativity of the Cartan subgroup identifies the orbital function on the product of the Cartan subgroup and the quotient as the descent of a continuous function. The product quotient map is open. Joint continuity therefore gives measurability of the parameter integral. Regularity of the compatible quotient measure on the second-countable locally compact quotient supplies the required measure finiteness conditions. The norm inequality for Bochner integrals gives the domination.

## Choice of a common cutoff

For a Cartan exponential chart with the stated Haar pullback identity and a prescribed Lie algebra neighborhood $D$, take a smooth bump $b$ supported inside $D$, the chart domain and the segment logarithm branch. The exponential image of the set where $b=1$ is a neighborhood $N$ of the identity. This choice precedes the choice of the invariant ambient cutoff $\chi$, so one can meet the conditions for finitely many Cartans simultaneously.

If the closed support of $\chi$ meets the Cartan subgroup only in $N$, `cartanWindow` is the smooth compactly supported function $a(X)=b(X)\chi(\exp X)$, equal to one near zero when $\chi$ equals one near the identity. For every adjoint-invariant $W$ and scalar $c$, the weight $caW$ then satisfies the Cartan change of variables from `CartanSegmentWeight` for every test whose localized Weyl terms are integrable. In particular the window is independent of the test and the phase parameter.
