# Adelic orbital disintegration for similitude tests

`SimilitudeOrbitalDisintegration` states the analytic input for the geometric comparison. Fix a global datum, the trace normalizations, the two tensor tests with their finite matching data and the real charts. Assume the diagonal Haar comparison and real matching. The finite comparison may omit the prescribed place.

There are common systems of centralizer and quotient measures on the two norm-one adelic groups. For each rational parameter regular elliptic at the stabilizing place, they give ordinary and twisted stable orbital sums with integrable orbital functions, invariant values and finite support modulo adelic conjugacy of the appropriate kind. `SimilitudeOrbitalTransport` requires topological group isomorphisms from the parameter's centralizer transporting its Haar measure throughout each fibre. At a rational point the isomorphism must identify the rational subgroups as well.

The twisted value is constant on classes locally twisted conjugate away from the stabilizing place. For every point of the upper fibre the two stable sums have the product description `SimilitudePrescribedOrbitalFactorization`, including its real factor of $1/l$ and good-place normalizations. With full matching both sums vanish if the upper fibre is empty.

This formulation separates the orbital integrals in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), pp. 288–291, (6.14), (6.17) and (6.22), from the rational multiplicities in those formulas. The common systems allow one to choose rational quotient measures before grouping any trace representatives. The statement includes the prescribed-place variant to keep track of the individual finite factor in the product. This module states the result.
