# Homology and maps out of a complex of pair modules

This is an internal construction for testing the summands in the comparison of
real and cohomological induction in Vogan, *Representations of Real Reductive
Lie Groups* (1981), Theorem 6.6.15, printed pp. 420–421. It gives a module on
which to test the class from `VoganProjectiveClass` after a change of complex,
for instance after taking coinvariants.

For a `ModuleChainComplex` write $d_n:E_{n+1}\to E_n$. The outgoing map in
degree $n$ is $d_{n-1}$ for $n>0$ and the zero endomorphism for $n=0$.
`cycleModule` is its kernel as a pair module. The preimage of $\operatorname{im} d_n$
under the inclusion of this kernel is stable under the group and Lie actions
by equivariance of $d_n$. The quotient by this submodule is `homology`. The
surjective map `toHomology` kills a cycle exactly when its image in $E_n$
belongs to $\operatorname{im} d_n$.

Given a pair map $f:E_n\to C$ with $f d_n=0$, `onHomology` restricts it to
cycles and uses this quotient. Equivariance can be checked on representatives.
Suppose `LiftsDifferentials` holds and for each $m<n$ there is a chain
endomorphism fixing $f$ by precomposition in degree $n$ and sending $m$-cycles
to boundaries. If $f$ is not a Hom boundary, `exists_cycle_of_not_boundary`
from `VoganCycleDetection` supplies a cycle where $f$ is nonzero. Its class
witnesses `onHomology_ne_zero`.
