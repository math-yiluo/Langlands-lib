# Laurent continuation of the pole-cleared standard genuine intertwiner

`KPIntertwiningRationalityStatement` expresses the Laurent continuation
of Kazhdan–Patterson Proposition I.2.3(b) and printed p. 66 in full
diagonal coordinates. Let \(F\) be nonarchimedean local with a primitive \(n\)-th root of
unity, \(n\geq1\) and positive rank \(r\). Use the parameter-\(c\) cover from
the central Steinberg kernel and its homomorphism to \(\mu_n(F)\) with
root defects \(H(x,y)^{-1}\), where \(H\) is the arithmetic Hilbert symbol
or its inverse. The supplied diagonal law is the law of
`steinbergKPCocycle_diagonal` with the Hilbert-symbol interchange law.
Take a local splitting and a continuous genuine inducing datum \(P\).
Choose a lift \(g\) of \(w\), a Haar measure on the actual lifted inversion
subgroup and a uniformizing element \(\varpi\).

## Family of operators

The parameter \(z\in(\mathbb C^\times)^r\) uses the uniformizer values
in the diagonal positions. Each operator \(R_w(z)\) goes from the
actual unramified twist \(P_z\) to its Weyl pullback, using normalized
induction in both spaces. For each fixed vector \(f\) and point \(x\) of
the cover, the scalar value of \(R_w(z)S_z(f)\) at \(x\) is the evaluation
of one finite Laurent combination. Here \(S_z\) is the actual
linear equivalence in `KPUnramifiedSections` and multiplies scalar
values by the Iwasawa monomial.

In the domain \(|\omega_{z,ij}^n(\varpi)|_{\mathbb C}<1\) for all
positive roots inverted by \(w\), the family value is
\[
 R_w(z)=\left(\prod_{\alpha>0,\,w\alpha<0} E(\omega_{z,\alpha}^n)\right) I_w(z).
\]
Here \(E=L^{-1}\), and \(I_w(z)\) realizes the absolutely convergent
standard integral with the supplied measure and lift. The assertion
includes existence of that integral map at every point of the domain.
It requires an intertwiner in the twisted fibres at every parameter,
including at zeros of the reciprocal Euler factor. Each root inequality is open. When \(n>0\), coordinates with sufficiently
small consecutive ratios enter all the inequalities at once. The
uniqueness lemma uses this open, nonempty chamber and Laurent density
to compare scalar values, and then uses scalar evaluation and the
section equivalence to recover the operators.

The simple-root coordinates of §I.2 give the subtorus of diagonal
parameters with product one by the substitution in `KPUnramifiedTwist`.
Fixed-point scalar evaluation of an output section uses its Iwasawa
monomial as well as the coefficients in the section coordinates. The
full-coordinate statement asks for a finite Laurent combination after
this evaluation.

Multiplying all coordinates by \(u\) multiplies the integral evaluated
at \(x\) by \(u^{\operatorname{ord}(\det \bar x)}\), where \(\bar x\) is
the linear projection. The unipotent integration variables have
determinant one, and the permutation determinant has valuation zero.
The reciprocal root factors depend only on coordinate ratios and are
unchanged. Thus the Laurent expression on the simple-root subtorus
extends to a Laurent expression on its product with the common
parameter torus. This expression is invariant under the finite kernel
of the multiplication map onto the full diagonal torus. Indeed the
integral has that invariance on the open convergence chamber, and
Laurent density extends it. The invariant Laurent monomials descend to
the full diagonal torus.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §I.2, p. 62 (PDF p. 29), for the coordinate sections and root
characters, Proposition I.2.3(b), p. 63 (PDF p. 30), and the continuation
construction, pp. 66–67 (PDF pp. 33–34).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
