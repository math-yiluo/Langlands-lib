# Choosing an interior face ray

`exists_genericFaceRayDirection` starts with a finite set \(T\) of exponents on the split component of a parabolic pair and a nonzero degree-\(d\) homogeneous part of a coefficient polynomial. It gives \(H\) in the open positive chamber for which the values \(\mu(H)\), \(\mu\in T\), are distinct and the coefficient of degree \(d\) of the restricted polynomial along \(tH\) is nonzero.

The open chamber is a finite intersection of open half-spaces and contains the regular element of the parabolic pair. In split coordinates, the degree-\(d\) ray coefficient is the evaluation of the degree-\(d\) homogeneous part. The product of this polynomial with the linear polynomials \((\mu-\mu')(H)\) for distinct \(\mu,\mu'\in T\) is nonzero. Its real nonvanishing locus is dense by `dense_realPolynomialNonvanishing` and hence meets the chamber.

When every active exponent has nonpositive real part on the open chamber, `neutralExponents_eq_of_nonpos` allows the finite set of active real-part-zero exponents to be computed at any interior point. A real part that vanishes there must vanish in every direction because the point can be perturbed in both signs of that direction within the open chamber.

This supplies an interior direction for using the highest-degree term in the face expansion in Langlands, *On the classification of irreducible representations of real algebraic groups*, Lemma 4.10. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
