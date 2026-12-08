# Weighted product averages of Levi functions

`finiteDimensional_leviSpan` shows that products of functions from
finite-dimensional block spaces span a finite-dimensional space on the Levi.
The proof expands each factor in a finite basis and distributes the product
over the resulting sums.

`prodWeightAverage` integrates right translates of a Levi function over a
product parameter space using the product measure and the product of the
block weights.

For `integral_prodWeight_mem_leviSpan`, each parameter space $K_i$ is
compact with a finite measure $\nu_i$, and the product $\sigma$-algebra
contains every open set of the product topology. The weights $c_i$,
translating maps $k_i$, and functions in the source spaces $U_i$ are
continuous. Fix a Levi element $a$ and assume that for every $w \in U_i$
the function

$$
m_i \longmapsto \int_{K_i} c_i(q_i)\, w(m_i k_i(q_i)a_i)\,d\nu_i(q_i)
$$

belongs to the target space $V_i$. Then `prodWeightAverage` sends
`leviSpan U` into `leviSpan V`.

On each product generator the weighted integrand splits by coordinate,
so the product integral is the product of the block integrals.
Every function in `leviSpan U` is continuous, so its weighted integrand
is continuous on the compact product space. It is measurable and bounded
there, hence integrable for the finite product measure. This justifies
extending the generator calculation by linearity. When the target block
spaces are finite-dimensional, `finiteDimensional_leviSpan` bounds the
averages in a fixed finite-dimensional space.
