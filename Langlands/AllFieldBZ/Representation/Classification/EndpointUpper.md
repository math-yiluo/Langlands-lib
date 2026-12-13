# From strict spectral inequalities to coefficient decay

The predicate `Strict` asks that for each compact open subgroup admitting all block Iwahori factorizations, every eigenvalue of the compressed action of a fundamental step have norm strictly below the square root of its weight. The argument follows `ProductLeviStrictChamberBound` for a single general linear group.

Given a neighborhood fixing the vector and functional, choose such a subgroup inside it. Admissibility makes the space of fixed vectors finite dimensional. There are finitely many steps and eigenvalues, so continuity gives a common positive gap in the exponent $1/2$. Allowing part of this gap in the endomorphism power estimate bounds the powers of each compression by a constant times $w^{m(1/2+\varepsilon)}$ for some common $\varepsilon>0$ and the corresponding weight $w$.

The product law from `EndpointChamber` and submultiplicativity give a bound for the compression at any lattice point. Pairing against the fixed functional yields `strict_chamber_bound`. For `strict_cell_coefficient_bound`, compactness and smoothness make the orbits of the vector and smooth dual vector under the integral group finite. Intersect their stabilizers and bound the finitely many constants to obtain one estimate on all the double cosets, with decay $\delta(\lambda)^{1/2+\varepsilon}$.
