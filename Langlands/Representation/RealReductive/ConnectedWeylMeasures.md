# Compatible measures for connected Weyl integration

The choice of measures relates the quotient integral in Weyl integration
to the full Haar integral in the compact Cartan identity limit of Wallach,
*Real Reductive Groups I* (1988), §7.6.1, printed pp. 254–255. The
normalization argument follows the quotient measure comparison in
`CompactCartanMomentIntegration`.

For a Cartan subgroup $H$ of ${}^0G$, `weylCartanHaar` uses probability
Haar measure if $H$ is compact and ordinary Haar measure otherwise. A
compact Cartan subalgebra gives a compact subgroup in inner type. For
connected $G$, the Cartan subgroup is abelian, hence its Haar measure is
also right invariant. Given any Haar measure $\mu$ on ${}^0G$, inner type
gives right invariance of $\mu$. The closed subgroup quotient measure
theorem now gives compatible measures on $H\backslash{}^0G$.
`exists_weylCartanMeasures` chooses these measures for every member of
the finite family simultaneously.

For a connected full group and a compact Cartan $\mathfrak t$, take
$X\in\mathfrak t$. Its exponential belongs to the corresponding Cartan
subgroup since it commutes with every element of the Cartan algebra.
The integrand $x\mapsto f(x^{-1}\exp(X)x)$ therefore descends to the
left quotient. If the restriction of $f$ to ${}^0G$ is continuous, the
integrand is measurable. For any compatible quotient measure with
right invariant probability measure on the Cartan subgroup, the constant
function one is a normalizing function. The descent identity then gives
`cartanOrbitalIntegral_exp_eq_full`, with no volume factor. The equality
uses total Bochner integrals and does not assert absolute convergence.
