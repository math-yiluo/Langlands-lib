# Laurent transforms on a complex torus

Arthur, *A stable trace formula III*, §5, pp. 67–68, uses finite Fourier
series on a compact torus attached to a Levi subgroup, together with
an equivariance condition for twists from the ambient group. This module
works in coordinates after a choice of lattice basis. It supplies the
characters for the invariant multiplier argument of `Torus`.

For a finite index type \(I\) let \(Y=(\mathbb C^\times)^I\) and
\(T=(S^1)^I\). The Laurent monomial with exponent \(m\in\mathbb Z^I\)
is \(y^m=\prod_i y_i^{m_i}\). Its restriction to \(T\) is a continuous
circle character. If \(m_i\ne 0\), the power map of degree \(m_i\)
on the circle is surjective, so we can choose a point supported in that
coordinate at which the character is \(-1\). The monomials form a
multiplicative monoid, so the algebra `laurentAlgebra` they generate is
also their linear span. Writing an element as a finitely supported sum
and enumerating its support proves `characterSum_of_laurent`.

Weights \(d_i\) in a finitely generated abelian group \(B\) specify
twists by additive real parameters \(\ell\) through multiplication by
\((\exp(i\ell(d_i)))_i\). The twist scalar on \(y^m\) is given by
\(\exp(i\ell(\sum_i m_i d_i))\). If the rank of \(B\) is strictly less
than \(|I|\), the weight map cannot be injective. Subtracting two
exponents with equal weight gives a nonzero exponent fixed in the sense
that its monomial is invariant under every twist.

`AffineAction` describes pullback of monomials by an integral invertible
change of exponent and a unitary translation. Every translated nonzero
exponent remains nonzero. Consequently the translates of its monomial
satisfy `AffineCharacters`, and both the translates and their reciprocals
belong to `laurentAlgebra`. These conclusions assume the specified shape
of the group action.
