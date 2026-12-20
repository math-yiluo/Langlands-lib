# The classical diagram with a marked standard summand

`ClassicalDiagramStatement` is a conditional form of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 6.5.1, pp. 114–118. It states the diagram on
the smooth induced representations of `StarMaps`, together with the
specialization of the dotted arrow on the embedded image. It separates
the implication from the construction of the classical models and from
the arithmetic in §7.

## The representation spaces

`StarKeyData` marks the one-block presentation, the inducing occurrence
and the standard summand. `StarAt` identifies the maximal induction and
the paired self-map with the binary realization of the packet operator
for the reflection `flipAll`. The selected inclusion `M.into` maps the
standard module into the full sorted induction. `M.Specialization` is the
input from Lemma 6.4.3 on the image of the selected module and the action
of the sorted operator there.

In the fiber at zero, `s` and `z` identify the sorted and maximal
inductions with those of the two-column diagram. The vertical map is
reordering followed by the standard quotient. Its continuation into the
opposite standard induction uses the inclusion of that quotient as the
image of the long operator. `PairedModels` compares the maximal inductions
before and after Weyl translation with the two product models in Lemma
6.3.1. The paired self-map in these coordinates must agree with the packet
operator. The three coordinate equalities refer separately to the top,
vertical and paired maps.

## Analytic and representation-theoretic inputs

* `UpperLine` uses a common multiplicative system at imaginary parameters,
  commutation of the reflection with the long Weyl element, continuation
  of the two paths and agreement of the restricted family with the six
  individual arrows in the rectangle.
* `IntegralLine` uses the two quotient measures obtained from one Haar
  measure, the two convergent integral realizations with their embeddings,
  continuation of their coefficients and the two prescribed multipliers.
  The maximal and refined lifts have the same ambient representative.
  The pure degree-two parameter and the inversion fields are supplied as
  inputs. The multipliers use the self-dual measures over the ground field
  and over the field of the GL block with the trace character.
* `Charts.Regular` concerns the two composites and the included maximal
  map. Injectivity is required of the normalized maximal operator in the
  product coordinates. The argument also uses the two residual
  self-dualities in `ResidualDual`.
* The packet input, principal block image, nonzero residual weight and
  reflection identity provide the hypotheses for the reflection clause of
  Lemma 6.3.1. The standard projection and its Whittaker chart, the
  quotient slices, the matched reordering models and the continuation
  hypotheses of `Reordering` specify the data for Step 5.

## Scalar and specialization

Write $S$ for the sorted operator, $V$ for the vertical map and $P$ for
the paired operator. The conclusion uses a single $c\ne 0$ obtained by
regular extension at zero of

\[
\frac{\gamma_A(s,{}^c\psi_{\rm GL}\otimes\psi_0,\psi_E)}
     {\gamma_A(s,{}^c\psi_{\rm GL}\otimes\phi_{\pi_0},\psi_E)} .
\]

Here the superscript on the GL block denotes field conjugation. The
relation on the full sorted induction is $PV=c\,VS$. Thus the arrow on
the maximal row of the commutative diagram is $c^{-1}P$. Before applying
the inducing isomorphisms the corresponding relation uses $c^{-1}$, and
`Charts.OnImage` uses this same inverse for the continuation of the dotted
arrow. The assertion does not require regularity on the entire opposite
standard induction.

The final clauses give the restriction to the marked standard module
and the degeneration when the Arthur length $b=2\beta+1$ is even. In this
case $\kappa=1/2$ by Definition 6.4.1. The selected inclusion is required
to be onto, so the sorted map is the identity on the entire top space
and the second row can be omitted. For odd length the selected top action
uses the residual component value, without requiring this inclusion to
be onto. The statement leaves the scalar equation of Corollary 6.5.2
separate.
