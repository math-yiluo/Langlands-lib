# Constant-term evaluation on an adelic covering

Let \(G\) be an affine group scheme locally of finite type over a number
field \(F\), and let \(\pi:E\to G(\mathbb A_F)\) be a covering homomorphism
of topological groups. For a represented closed subgroup \(j:H\to G\),
let \(j_H\) be a continuous lift of its adelic image that agrees on
rational points with a homomorphism \(\sigma:G(F)\to E\).
For a function \(\phi\) invariant under \(\sigma(G(F))\), the integrand
\(n\mapsto \phi(j_H(n)e)\) descends to the rational quotient of the adelic
image of \(H\).
`coverConstantTermIntegrand` defines this descent using agreement of
the lifts on the rational subgroup. A continuous \(\phi\) gives a
continuous integrand by the quotient topology.

When the rational quotient is compact,
`UniformGrowthFrechetSpace.constantTermEvaluation` gives a continuous
complex-linear functional on the uniform moderate growth space of level
\(L\) and exponent \(R\). Its value on \(\phi\) is
`coverSubgroupConstantTerm j jH φ e`. Evaluation of the quotient
integrand at the chosen representative identifies this integral with
integration of the continuous descent. On the compact quotient every such
integrand is integrable, so integration gives linearity.

For continuity, choose a compact subset of the adelic subgroup meeting
every rational coset. The weight \(\|\pi(j_H(n)e)\|^R\) is continuous and
bounded by some \(B>0\) on this subset. The value of \(\phi\) at each
lifted representative is bounded in absolute value by the weight times
the supremum norm of the weighted derivative for \(1\) in the enveloping
algebra. The normalized quotient measure has mass one, so the resulting
integral is bounded by \(B\) times that seminorm. This is the covering
version of the argument in `Langlands.Automorphic.GroupSchemeUniformGrowthConstantTerm`.
