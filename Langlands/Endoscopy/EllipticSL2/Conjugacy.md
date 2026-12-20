# Rational classes in an elliptic trace fibre of SL₂

`Langlands.Endoscopy.EllipticSL2.ConjugacyStatement` states the matrix
parametrization of T. Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, §2.2, pp. 52–54, including (2.2.1). See also Definition
3.1 and Remark 3.2 on p. 60 and the cohomological interpretation in
Example 3.4 on p. 61 (`singapore-endoscopy-beyond-2024`, PDF pp. 65–67
and 73–74, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Take a field $F$ of characteristic zero, a nonsquare $d$, and the quadratic
field $E=F(\eta)$ with $\eta^2=d$. For $z=a+b\eta$ of norm one with
$b\ne 0$ let $\gamma=M_d(z)$ using [the matrix embedding](Matrix.md).
The proposition asks for the following descriptions of the set of
$\delta\in\mathrm{SL}_2(F)$ with trace equal to that of $\gamma$.

* For every algebraically closed extension $K/F$ the set consists exactly
  of the elements conjugate to $\gamma$ in $\mathrm{SL}_2(K)$. This is
  the geometric notion of stable class for the regular elements here.
* It consists exactly of the $\mathrm{GL}_2(F)$ conjugates of $\gamma$.
  The common determinant is one, so equality of traces amounts to
  equality of characteristic polynomials.
* There is a surjective label on this trace fibre with values in
  $F^\times/N_{E/F}(E^\times)$. For **every** transporter with
  $\delta=g\gamma g^{-1}$ the value at $\delta$ is the class of $\det g$.
  Two labels coincide exactly for matrices conjugate in $\mathrm{SL}_2(F)$.
  Thus the labelling prescribes a bijection on rational classes without
  choosing representatives of those classes in the statement.
* The inverse matrix is rationally conjugate to $\gamma$ if and only if
  $-1$ is a norm. This tests the change $b\mapsto-b$ discussed on p. 54.

The subgroup in the quotient is the image of **all** units of $E$ under
the norm, as in the exact sequence on p. 53. The local cardinality two
and the comparison with the cohomological invariant of Example 3.4
are separate assertions. This module contains the statement only.
