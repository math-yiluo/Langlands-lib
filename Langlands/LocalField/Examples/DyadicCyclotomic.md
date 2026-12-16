# A dyadic tower and the unit norm congruence

The namespace `Langlands.LocalField.DyadicCyclotomic` constructs two fields in
`Type 0`. Opening the namespace activates the scoped instances. The generators
are the second basis vectors of two `QuadraticAlgebra` models.

* `F` is the field obtained from `ℚ_[2]` by adjoining `sqrtTwo`, denoted by
  \(s\), with \(s^2=2\). Its topology, valuative relation and local-field
  structure come from `Langlands.LocalField.FiniteExtension` over `ℚ_[2]`.
* Put \(d=2-s\). The field `E` over `F` has basis \(1,w\) with
  \(w^2=-d+dw\). It has Mathlib's `Algebra.IsQuadraticExtension F E`
  instance. The scoped normed field on `E` is `FiniteExtension.normedField F E`.
  The automorphism `c` is quadratic conjugation. Set `zeta` equal to \(1-w\)
  and `i` equal to \(\mathrm{zeta}^2\). The equation for \(w\) is the shift
  of \(Z^2-sZ+1=0\) by \(Z=1-w\), giving the eighth-root model.

## Construction and normalization

For a local field \(K\) in `Type 0`, write \(v=\texttt{FML.ord}\ K\),
so \(v(0)=\infty\). In the quadratic algebra with \(u^2=A+Bu\), assume
\(v(A)=1\) and \(v(B)\ge1\). For \(z=a+bu\) the coordinate norm is
\(N(z)=a^2+Bab-Ab^2\). The lemma `ord_quadraticNorm` proves

\[
  v(N(z))=\min(2v(a),1+2v(b)).
\]

When both coordinates are nonzero, if \(v(a)\le v(b)\) the first term
has strictly smallest order. Otherwise \(v(a)\ge v(b)+1\), so the last
term has strictly smallest order. Zero coordinates are treated directly.
A root \(r\) of the defining equation in \(K\) would give \(N(-r+u)=0\),
whereas the formula bounds its order by one. This proves the no-root
conditions used by the two field instances.

`quadratic_norm_le_iff` compares spectral norms on such a quadratic field by
reversing the order comparison of the two coordinate norms. This comparison
only requires the no-root condition. Indeed the spectral norm is invariant
under `quadraticConjugation` and extends `LocalGalois.localNormedField K`.
Consequently its square at \(z\) is the base norm of \(N(z)\), since the
image of \(N(z)\) is \(z\bar z\). The base norm induces the original
valuative relation, which `FML.ord` measures in reverse order.

In `ℚ_[2]`, Mathlib's discrete norm bound puts every norm strictly below
one at most at the norm of two. Surjectivity of the normalized order then
gives `ord_two_padic`. In `F`, `ord_le_iff` and `ord_pos_iff` use the
spectral comparison. The coordinate norm of \(s\) is \(-2\), so \(s\)
has least positive order and `ord_sqrtTwo` gives \(v_F(s)=1\).
Squaring gives `ord_two`, \(v_F(2)=2\), and the unequal orders in
\(2-s\) give `ord_d`, \(v_F(d)=1\). This supplies the hypotheses for
the second quadratic construction.

## Statement

`NormCongruenceStatement` asserts all the following for these concrete fields.

* \(c\ne\mathrm{id}\), \(c(i)=-i\) and \(i^2=-1\).
* The determinant norm `Algebra.norm F w` has `FML.ord F` equal to one.
* In the spectral norm of `E`, \(0<\|2\|<1\) and
  \(\|2\|<\|w c(w)\|<1\).
* Every \(x\in E\) of norm one satisfies \(\|x c(x)-1\|\le\|2\|\).
* Every \(x\in E\) with \(c(x)=-x\) and \(\|x\|<1\) satisfies
  \(\|x\|^2\le\|2\|\).

## Origin

This is the local arithmetic of the Library's
[ramified unitary example](../../../notes/renard/v53-subalgebra-finiteness-counterexample.md),
section “Fields and the norm group”. Its proper order
\(\mathbb Z_2+2s\mathbb Z_2\) consists of elements with even second
coordinate. For units the first coordinate is odd, so the inclusion of
unit norms in that order takes the form of the congruence modulo \(2\)
above. The skew bound reflects the line \(Fi\) and \(s^2=2\).
The order calculation generalizes the argument of
[`WildLaurentQuadratic`](WildLaurentQuadratic.md) to Eisenstein quadratics
with arbitrary linear coefficient of order at least one. This module
states the norm bounds and constructs their fields. It makes no assertion
about the group or its Hecke algebra.
