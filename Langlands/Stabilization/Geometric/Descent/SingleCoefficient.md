# Noncentral rational descent with a unique coefficient function

`SingleCoefficientStatement` is a conditional specialization of Arthur,
*A stable trace formula II. Global descent formulas*, §1, (1.4) and
Theorem 1.1, (1.8). It includes an independence assertion for the
individual summands. The identity extension gives trivial central data.
Assume that \(G_{\rm der}\) is simply connected.

For all sufficiently large finite sets \(S\) of places, consider an
admissible ordinary basis label \(e\) with noncentral semisimple part
\(c\). The statement ranges over resolved systems and their raw
families. It uses the induction hypothesis on smaller groups from
Arthur II p. 15. Its other hypotheses are

* `DescendantLevelsStatement`, `UnipotentRawProjectionStatement`
  and `DescendantDimensionStatement`,
* projection of the ambient raw expansion at \(e\) when \(e\) is
  elliptic and nonunipotent,
* for each rational class admitting a `BoundedRep`, at least one such
  lift with an `InnerSlice` satisfying `Compares`.

The last input specifies a descendant in the system, test closure under
inner conjugation, regular germ matching, detection and basis
normalization, finite local unipotent classes and ordinary descent on
rational pairs. For the raw coefficients and the recursion see Arthur,
*A stable trace formula I. General expansions*, §2, pp. 27–30,
(2.4)–(2.6), and §7. These hypotheses do not prescribe the result of
summing over the rational fibre.

There is a unique function \(f\) on the rational fibre of \(c\) with
the following properties. It is zero on classes admitting no bounded
representative. For **every** compatible choice at a bounded class
\(d\), with descendant \(H\) and unipotent coordinate \(\alpha\) given
by `InnerSlice.coordinate`,
\[
   f(d)=a^H_{\rm ell}(\alpha)=a^{H,\mathcal E}_{\rm ell}(\alpha).
\]
The coordinate is defined on the distribution basis itself, as required
for general unipotent distributions in Arthur II pp. 16–17.
For arbitrary outer representatives the weighted function has finite
support and
\[
   a^G_{\rm ell}(e)=\sum_d i^G(S,d)f(d).
\]
When \(G\) is quasi-split, \(a^{G,\mathcal E}_{\rm ell}(e)\) equals
this same sum. The weights use the original levels. This last conclusion
covers the noncentral quasi-split case of (1.8) on the extended elliptic
set and allows any admissible ordinary label with the stated hypotheses.
It leaves the general ambient endoscopic comparison open.
