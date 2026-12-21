# Two torus points over each nonsplit trace of SL₂

The sum over tori in Labesse–Langlands (5.9) uses one torus per
isomorphism class of quadratic extensions. `Quadratics F` indexes them
by the intermediate fields of degree two in $\overline F$. For a number
field $F$, `TraceIndexStatement` requires exactly one such subfield
isomorphic to each quadratic extension. A `Presentation` of that subfield
chooses a nonsquare $d$ and an $F$-algebra isomorphism from
$F[\eta]/(\eta^2-d)$ to it. Such choices exist simultaneously. The
quadratic extensions are normal, explaining why isomorphism classes
give actual subfields, and a nonzero trace-zero element supplies the
square root coordinate.

For any such choices $p$, the statement asserts existence and uniqueness
of `TraceIndex p`. Its two maps are
$$
\coprod_E T_E(F)_{\rm reg}\ \xrightarrow{\ \mathrm{tr}\ }\
\{t\in F:t^2-4\notin F^2\}
\ \lhook\joinrel\longrightarrow\
\{\text{conjugacy classes in }\mathrm{SL}_2(\overline F)\}.
$$
Here $F^2$ denotes the set of squares, including zero. The domain
`TorusPoints p` consists of the norm-one units $a+b\eta$ with $b\ne0$.
The first map is the trace of the [embedded matrix](../../../Endoscopy/EllipticSL2/Matrix.md),
and the composite gives its [geometric class](Determinant.md). The
rational matrices mapping to the class of $t$ are exactly those of
trace $t$. Indeed the common separable characteristic polynomial
$X^2-tX+1$ determines geometric conjugacy, and the determinant of a
diagonalizing basis can be adjusted by rescaling one column.

The fibre over every such $t$ has cardinality two. In the fibre of
$(E,z)$ the other element is $(E,z^{-1})$, with $z^{-1}\ne z$.
The underlying calculation is
$$
t=2a,\qquad t^2-4=4db^2,\qquad z^{-1}=a-b\eta.
$$
Conversely, adjoining $\sqrt{t^2-4}$ determines the quadratic field,
and $(t\pm\sqrt{t^2-4})/2$ are the two possible units. This counts
representatives of a **geometric** class. No rational conjugacy between
the two matrices is required.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–756, stable conjugacy before (5.7) and the count of two
  representatives immediately before (5.9).
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  Lemma 9.7, p. 396, for the general role of isomorphisms of endoscopic
  data in counting geometric representatives. This statement treats the
  rank-one count directly in trace coordinates.
