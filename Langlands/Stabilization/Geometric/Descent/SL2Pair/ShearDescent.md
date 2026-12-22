# The shear contribution at the rational quarter turn

In the setting of Arthur, *A stable trace formula II. Global descent
formulas*, §1, (1.8), and §2, (2.8), consider the rational lift
$c=(t,1)$ in $SL_2\times SL_2$ over $\mathbb Q$, with $t$ the quarter
turn. Here the quotient is the identity. Assume `Hilbert90Statement` and
`RestrictedProductStatement` for the ambient global group, `JordanStatement`
for the factorization and `CentralizerStatement` for the centralizer.
Let $S$ be finite and contain every archimedean place.

Given an isomorphism from the model $T\times SL_2$ to a component $H_j$
of a global K-group, `shearEmbedding` composes the inverse with the model
inclusion. The resulting map represents the full centralizer, and on
rational points it takes the shear representative to $u$. `shearDescendant`
localizes the inclusion. By naturality of localization,
`shearDescendant_jordan` recovers $\gamma_S$ as the product of $c_S$ and
the image of the shear tuple.

For a distribution basis on $H$ with trivial central character,
`shearLabel` is `shearIndex` in the unipotent set on the specified tuple
of components. This follows by computing its semisimple orbit at $1$.
Assume `ConjugationCompatible` on that tuple. For any function $b$ on
the invariant indices, `shearTerm` multiplies the inner orbit sum by
the invariant weight and the reciprocal order of the rational component
group. `shearTerm_eq` shows that the result is $b$ at the shear index.
The weight and the component order are both one, and the inner orbit
is a singleton by connectedness. This evaluates the contribution of $c$,
without asserting uniqueness of a matching global lift or identifying the
whole sum with an ambient coefficient.
