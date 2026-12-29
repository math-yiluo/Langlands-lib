# Measured descent at a quarter turn and a shear

`MeasuredSpecializationStatement` concerns the ordinary Jordan block of
\[
  \left(\begin{pmatrix}0&1\\-1&0\end{pmatrix},
        \begin{pmatrix}1&1\\0&1\end{pmatrix}\right)
  \quad\text{in }G=SL_2\times SL_2\text{ over }\mathbb Q .
\]
The semisimple part is the quarter turn paired with the identity. Its
connected centralizer model \(H\) is the norm-one torus for
\(\mathbb Q(i)\) times the second \(SL_2\). Both groups use trivial
central data. Take a finite \(S\) containing the real and dyadic places.

This is a specialization of the rational sums and Jordan correspondence
in Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–16, (1.4), (1.5), (1.8) and §2, (2.8). The orbital measures,
raw coefficients, projection and quasisplit coefficient recursion use
*A stable trace formula I. General expansions*, §1, (1.4), (1.6),
§2, (2.4)–(2.6) and §7, (7.4). The test criterion and uniqueness of
the supported rescaling are additional linear algebra for choosing the
coordinates in this example.

Fix test spaces, distribution bases \(D,E\), coefficient families
\(C,A\), ordinary germ transport \(R\) and raw functions on the two
groups. Let \(e\) be the distinguished orbital index in \(D\) and
\(b\) the model shear label in \(E\). The hypotheses require

* closure of the model tests under inner conjugation and `ShearTests`,
  giving finite detection of each distribution in both directions
  and quotient measure matches for the other orbits of the block,
  with the prescribed normalization on regular stable classes,
* `RawQuarterTurn`, including the measured ordinary descent formula
  at the distinguished orbit and its orbital measure ratios,
* projection at \(e\) for the split levels, the unipotent raw source
  on the model for the induced levels and `C.EllipticInputs`, the
  support and admissibility conditions for the elliptic inputs.

The proposition asserts uniqueness of the rescaling of orbital vectors
supported in this part and semisimple block for which an ordinary basis
assembly exists. For **every** such assembly, write \(B,C'\) for its
basis and transported coefficients and \(g\) for the orbital index in
\(B\). The coordinate of \(b\) is the quarter-turn label. The index
\(g\) is admissible, elliptic and extended elliptic, and lies outside
the unipotent domain. The model index is admissible, elliptic unipotent
and extended elliptic unipotent. Projection still holds at \(g\).

There is a general `InvariantTerm` at the bounded quarter-turn
representative with problem given by \(H,E,A\). Its two values are
\(a^H_{\rm ell}(b)\) and \(a^{H,\mathcal E}_{\rm ell}(b)\).
In the associated `InvariantSum` the rational weight is one at the
class of this term and zero elsewhere. Both ambient coefficients
\(a^G_{\rm ell}(g)\) and \(a^{G,\mathcal E}_{\rm ell}(g)\) equal
their respective rational sums, with finite support for every choice
of representatives. The endoscopic formula also holds in the
single-label form `TrivialQuotient.SingleDescent`. The assertion about
support concerns the weight and allows other classes in the fibre.
