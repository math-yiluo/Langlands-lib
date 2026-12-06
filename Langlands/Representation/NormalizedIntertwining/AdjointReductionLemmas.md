# Auxiliary lemmas for the normalized adjoint

`continuous_maximalCompact_pairing` puts two induced sections in a common right stabilizer by intersecting their open stabilizers in \(K\). The pairing of their values is constant on each coset \(kK'\) of the resulting subgroup \(K'\), so it is continuous. The compactness of \(K\) gives integrability for the given Haar measure. When a polynomial chart for a rational family takes values in a submodule of integrable sections, `exists_coeff_of_linearOn` uses `LinearMap.exists_extend` to extend the integral functional from that submodule to the ambient vector space. Evaluation on the finitely many chart coefficients then expresses the integral of each chart value as a finite linear combination of the scalar evaluations.

`exists_centralSign` evaluates the unitary central character at \(-1\). Its square is one, so it is real and acts by that scalar on every vector of the corresponding block.

`exists_normalizingNumerator_ne_zero` uses nonvanishing of the normalized L-polynomials at zero and the fact that \(\lvert q^{-(1+t_i-t_j)}\rvert\) becomes uniformly small over the finite set of inversions on a sufficiently deep cone. `eq_zero_of_eq_zero_on_cone` proves that every cone of the form \(\operatorname{Re}(t_i-t_j)>C\) for the inversions is open and contains the point \(t_i=(|C|+1)\sigma i\), with \(\sigma i\) read as an integer index. It applies the analytic identity theorem on the connected parameter space.

These are consequences of smooth induction, the unitary central character, the normalized L-polynomial generator, and analytic uniqueness. They are used to compare the normalized operators through their rational compact charts.
