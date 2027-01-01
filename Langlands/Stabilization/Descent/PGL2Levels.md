# Omitted places for the projective involution

`PGL2LevelsStatement` concerns Mœglin–Waldspurger, vol. 2, VI.1.1 (p. 592),
VI.2.3 (pp. 625–626) and VII.1.6 (pp. 760–761). The local field at a finite
place of $\mathbb Q$ is indexed by `Rat.HeightOneSpectrum.primesEquiv`.
`Covers` requires all archimedean places and exactly the prescribed finite
primes. The initial bad set and the bound $N$ may be chosen to include the
auxiliary data. The assertion allows a finite enlargement containing all
primes up to $\max(5,N+1)$.

The matrix and its inverse have integral entries at every prime. Its two
eigenvalues sum to zero and have product one. Either root ratio is therefore
$-1$. At odd primes both $-1$ and $-2$ are units, giving `GoodRoot`. Inertia
fixes both eigenvalues, since replacing a square root of $-1$ by its negative
changes it by a unit and hence changes the residue. Thus the quadratic
splitting action is unramified away from two.

`StandardOutside` records the coordinate compatibility needed to apply
these tests in `Input.Parameters.Outside`. The parameter roots must read
these eigenvalue ratios. The local projective coordinate map must carry the
integral matrices into the chosen hyperspecial coset, and the class of the
projected matrix must have the prescribed local parameter. The arithmetic
and integrality assertions themselves are independent of those maps. With
the maps, the actual level intersection follows by using the matrix itself,
which is the intersection formulation of the last two tests in VII.1.6
used by `GoodLevel`. The assertion does not construct the pinned local
parameter maps of an arbitrary system.
