# Finite vectors from integrating a left-finite test

Let \(G\) be a topological group with a left-invariant Borel measure
\(\nu\) finite on compact sets, and let \(\pi\) be a jointly continuous
representation on a complex Banach space \(E\). For \(x\in E\),
`testWeightedOrbitMap` sends a compactly supported continuous test \(f\)
linearly to the weighted orbit integral
\[
L_x(f)=\int_G f(g)\,\pi(g)x\,d\nu(g).
\]
The integrand is continuous with support contained in that of \(f\).

Let \(K\) be a subgroup of \(G\) and suppose that the functions
\(f_k(g)=f(k^{-1}g)\), for \(k\in K\), span a finite-dimensional
space. The change of variable \(g=ky\) gives
\(L_x(f_k)=\pi(k)L_x(f)\). The theorem
`isFiniteVector_testWeightedOrbit_of_leftFinite` uses the injective
coercion to ordinary functions to transfer finite dimensionality to the
span of the compactly supported continuous translates. Its image under
\(L_x\) contains the orbit of \(L_x(f)\), giving \(K\)-finiteness.
This is the weighted averaging argument with compact support on \(G\)
as the integrability hypothesis.
