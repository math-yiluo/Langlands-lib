# From stable evaluations to a finite unipotent assignment

This is a sufficient test criterion for a step of the rational regrouping
in James Arthur, *A stable trace formula II. Global descent formulas*,
§6, (6.6)–(6.9), pp. 79–82. The measured evaluations include the
component normalization of II (2.8), p. 25. The finite rows are those
of *A stable trace formula I. General expansions*, (7.3), p. 94.

Fix two measured presentations $X,Y$ with lines $L,N$ over the same
ambient label $e$. Use a datum map $M$ on the resolved descendant case
of $X$ and full matching of its proper transfers. At every visible label,
`tests_unipotent` shows that the image under the corresponding test
transfer is unipotent whenever present. For a proper datum this uses
the toral image hypothesis of $M$. For the principal transfer the image
retains the original label.

For every parameter $j$ and unipotent index $u$ with nonzero coefficient,
fix a `ReferenceEntry` on $N$ for the stable label specified by the
common parameter labels. This requires a test transfer whose image
at that label, if present, is unipotent. Its entry at the ordinary index
of $N$, multiplied by the proportionality scalar of $N$, must be
$\delta_j(u)$. The reference entries are input data.

`Line.SourceTests` requires alignment of the two lines and two comparisons
at a rational class $z$. Each comparison concerns transfers of ordinary
descents of an arbitrary admissible ambient test, with support and germ
matching as in `MeasuredOrbit.Transfers`.

* At an unmatched visible label of nonzero stable coefficient, there
  must be a transfer on the $X$ side with zero stable evaluation.
* For a matched label over $(j,u)$ of nonzero parameter coefficient, there
  must be transfers on both sides of the same test. The stable evaluation
  on the $X$ side must equal that on the $Y$ side multiplied by
  $m_j^{-1}\,\mathrm{phase}_j(z)\,\theta_j$, where $m_j$ is the cardinality
  of the fibre of data over $j$. The product of the phase and $\theta_j$
  is `RationalTerm.transferScale`.

Suppose the quotient has simply connected derived group, the ambient
basis has elliptic local variation and $e$ is admissible with the
semisimple part of each presentation. `SourceTests.supported` applies
`Line.transfer_zero` to the first comparison and `Line.transfer_eq` to
the second. In the latter case `Line.evaluate` identifies the reference
value with $\delta_j(u)$. Associativity gives precisely the full
`RationalTerm.factor` divided by $m_j$. No division by a transfer entry
is needed.

`SourceTests.assignment` additionally assumes `X.C.EllipticComparison`,
Global Theorem 1 of I for the descendant coefficient case. It applies
`Supported.assignment`, using in particular the support assertion for
nonzero residual terms. In the noncentral reduction this comparison
comes from strict induction on the smaller descendant as in II, p. 82.
The test comparisons themselves remain hypotheses.
