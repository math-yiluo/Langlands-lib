# The integral lattice and its annihilator

`integralDuality` proves `IntegralDualityStatement`. This is the
linear algebra argument for the self-duality in Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §10.5 (2), p. 216.

Write \(d_i\) for the left dual basis to \(b_j\), so that
\(B(d_i,b_j)=\delta_{ij}\). Exclude the support of the conductor
divisor and the places where any \(B(b_i,b_j)\) or any coordinate of
any \(d_i\) fails to be integral. The diagonal finite adele of each of
these finitely many scalars is integral at almost every place.
The exclusions therefore work for every local realization of the data.

Fix a remaining place and use the images of \(b_i\) as coordinates.
The coordinate map and its inverse are continuous by the module
topologies. The lattice \(L\) corresponds to a finite product of compact
open valuation rings. At conductor exponent zero, the scalar lattice
duality theorem `forall_mul_eq_one_iff_mem_additiveLattice` says that
\(\psi_v(rt)=1\) for every integral \(r\) exactly when \(t\) is integral.

Expanding both arguments of \(C\) in the basis shows \(C(L,L)\)
is integral, so the scalar test at \(r=1\) gives one inclusion.
Conversely, every integral multiple of the image of \(d_i\) belongs
to \(L\). Pairing the image of \(d_i\) against a local vector extracts
its \(i\)-th coordinate, as can be checked on basis vectors. Testing
the annihilator condition on all these multiples therefore forces
every coordinate to be integral by the same scalar theorem.
