# Integrating over the fibres of the class map

`classSum` regroups the sum on the covering group by the map $p$ with
`Fintype.sum_fiberwise`. For each ambient class $i$, the result
`classPartition` gives the partition by quotient charts indexed by $p^{-1}(i)$.
By `quotientChart` these are open embeddings, with the pushforward of each
covering quotient measure equal to the ambient measure restricted to that
chart. In `integral_on_charts` the integrability hypothesis allows finite
additivity on the measurable partition. The formula for integration against
a measure mapped by a measurable embedding converts each term to the
corresponding covering integral.

It remains to compare the two functions on each chart. The formula
`weightTransport` with both scale factors one proves equality of the convex
hull volumes after the given linear change of variables and common
translation. At the point represented by $h$ the ambient argument of the
unit test is
$$
 (a_rj(h))^{-1}x_{p(r)}=j(h^{-1})f(y_r)=f(h^{-1}y_r).
$$
The preimage condition gives exactly the unit test at $h^{-1}y_r$.
The coefficient $c_i$ is constant on the fibre and factors through its sum.
