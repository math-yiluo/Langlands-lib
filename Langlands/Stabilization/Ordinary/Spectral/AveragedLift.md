# Preserving a central projection while imposing compact types

Arthur, *A stable trace formula I*, §3, pp. 38–39, describes the test spaces used in the character comparison of §6, pp. 88–89, (6.6). The following derived lifting criterion addresses one issue in using smooth adelic tests there.

Take `CentralDatum` for an affine group scheme over a number field, locally of finite type and smooth of relative dimension $d$. Write $H$ for the norm-one subgroup, $K$ for the chosen archimedean compact subgroup and $Z$ for the central subgroup. The homomorphism `rotation` gives the continuous inclusion $j$ of $K$ in $H$, since compact subgroups have trivial height. For an adelic test $f$ satisfying `IsAdelicTestFunction`, `raw` is its compactly supported restriction to $H$. Put

$$
p(x)=\int_{Z\cap H}f(zx)\zeta(z)\,dz.
$$

Suppose that all functions $k\mapsto p(j(k)^{-1}x)$ and $k\mapsto p(xj(k))$, as $x$ varies in $H$, lie in a common finite-dimensional space of functions on $K$. Then `averaged_lift` gives an ordinary norm-one test whose projection agrees with that of `raw` on the entire central height domain.

For the proof use Haar measure on $K$. Density of the finite weights and `reproduce_projection` give one weight $w$ for the common space. First average $f(xj(k))$ against $w(k)$. Associativity and reproduction show that this preserves $p$. Apply the same argument to the left translates of the result, commuting $z$ with $j(k)^{-1}$. Both averages preserve the adelic test conditions. The right average has finite right translation span. The left average preserves this property and gives finite left translation span as well. Hence `mem_ordinary_space` applies, and `CentralFibre.project_eq_iff` propagates the equality from $H$ to the full domain.

Existence of the initial smooth lift and the coefficient bound are hypotheses.
