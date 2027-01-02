# Meromorphic Weyl operators on compact-finite Hilbert vectors

`WeylFiniteStatement` transfers an operator family from smooth normalized
induction to the compact-finite vectors in the Hilbert spaces. Let $w$ be
a Weyl lift from $P$ to $Q$ for a linear real reductive group and let
$\sigma$ be irreducible and unitary on the zero Levi. Fix the source
parameter $x$ and the target parameter $y=w(x)$, with inducing data
$w\sigma$ at the target. Write $H,H'$ for the compact-finite vectors in
these fixed Hilbert pictures.

For any `WeylLift.MeromorphicFamily` the statement gives a family of
$K$-equivariant linear maps $U(\nu):H\to H'$. Each input has a single
compact-finite smooth representative at $x$. For every $\nu$, transport
this representative to $\nu$, apply the smooth intertwiner, transport back
to $y$ and embed in Hilbert induction. This gives exactly $U(\nu)$ on that
input. As $\nu$ varies the outputs span a finite-dimensional subspace and
are analytic in the Hilbert norm on the regular set. Every continuous linear
functional on the target Hilbert space gives a meromorphic coefficient on
the full split dual with this open dense regular set. No regularity is
asserted for the specified values off the regular set.

The conclusion applies in particular to `WeylLift.unnormalized`. Take any
Borel measure finite on compact sets on the Weyl quotient satisfying
`WeylLift.MeasureLaw`, which specifies right translations and Levi
conjugation. In a nonempty chamber past some nonnegative threshold, the
operators there realize the absolutely convergent integral on all smooth
inputs. In the Library convention the integrand at the class of $n$ in
the target radical is $F(g n^{-1}w)$, using the representative of the
lift. The measure is kept fixed. This result supplies no normalization or
unitarity assertion for the operator.

The application is to the unnormalized operators discussed in Arthur,
*On the Fourier transforms of weighted orbital integrals*, §2, pp. 171–172.
The precise quotient and continuation here are those of `ArchimedeanWeyl`
and `ArchimedeanSameLevi`. The transfer uses admissibility, smooth
reconstruction and the finite expansion of `ArchimedeanPicture`.
