# Separating the ambient form from a locally trivial change

For a regular rational similitude $\gamma$ in the Harris division algebra,
write $G(x)=x\sigma(x)$ and take the central representative $s_q$ of a
locally standard regular form class $q$. The choice comes from
`HarrisPeriodReference.chosen` and `harrisFormArithmetic`. For a
`LocalGramLift` $x$, `LocalGramLift.change` is the virtual change with unit
$$s_q G(x).$$
The symmetry and commutation with $\gamma$ follow from centrality of $s_q$
and the defining commutation of a lift.

The module proves three assertions about this construction.

* `change_locallyGram` gives triviality in the centralizer norm quotient at
  every completion. At infinity the central real root witnesses this for
  $s_q$. At a finite place evaluate the inverse central adelic frame and
  its multiplier there. Multiplying by $G(x)$ preserves local triviality.
* `exists_change` represents every locally trivial change up to rational
  equivalence. Its local norm factors give ordinary Gram factors. By
  `exists_harrisFiniteAdelicGram` and the normalization in
  `HarrisRegularFormHasseKernel`, a rational scalar multiple represents
  a locally standard form. Its class $q$ gives a rational congruence with
  $s_q$. This writes a scalar multiple of the change as $s_q G(x)$.
  Cancelling $s_q$ gives commutation with $\gamma$ and local triviality
  of $G(x)$, so $x$ is a lift.
* `change_equivalent_iff`, assuming Harris signature charts, identifies
  rational equivalence with equality of $q$ and equality of the relative
  Hasse classes of the lifts. A rational centralizer norm relation on the
  two products is an ordinary Gram transformation since the regular
  centralizer is commutative. Composing with the transformations supplied
  by the two lifts relates the central forms. The class comparison in
  `HarrisRegularFormHasseKernel` then gives equality of their positive
  rational classes. After cancelling their common representative,
  `LocalGramLift.relative_eq_iff` applies in both directions.

`GramRelatedAt.map` transports witnesses by change of coefficients,
including the identifications between the concrete completion fields and
their presentations as commutative algebras in the Hasse kernel.
