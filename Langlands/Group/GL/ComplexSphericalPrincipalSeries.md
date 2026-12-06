# The spherical integral for the normalized unramified principal series

Let \(F\) be a nonarchimedean local field with residue cardinality \(q\)
and a uniformizer of order one. For the normalized unramified principal
series of \(\mathrm{GL}_{m+1}(F)\), `principalSeriesExponentCharacter`
restricts the normalized Borel character to diagonal uniformizer
powers. Its half-modulus factor uses the positive square root of \(q\).
The Iwasawa covariance rules identify the normalized spherical section,
evaluated as a function on the group, with `ComplexSpherical.spherical`
for this character. Both have value one at the identity.

On the exponent \(e_i-e_j\) the half modulus is \(q^{i-j}\).
It cancels the factor \(q^{j-i}\) in `rootValue`, leaving the quotient
\(z_i/z_j\) of the supplied Satake parameters. The Lean proof computes
the half modulus and the inducing character separately on the two
coordinate exponents. The Gindikin–Karpelevich product then gives the
intertwining value at the identity when \(|z_i/z_j|<1\) for each
inverted pair. Each factor includes the Haar volume of the integer ring.

The comparison uses normalized induction as in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1, p. 607. The spherical calculation
is the linear case of Kazhdan–Patterson, *Metaplectic forms*, §I.2,
Proposition I.2.4.
