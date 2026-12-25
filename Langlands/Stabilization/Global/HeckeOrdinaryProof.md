# The ordinary main trace on the selected space

`Langlands.Stabilization.Global.heckeOrdinary` proves
`HeckeOrdinaryStatement`. The statement concerns the ordinary $M=G$ term
in the spectral expansion of Arthur, *The Endoscopic Classification of
Representations*, §3.3, pp. 144–145, in the normalization of
`HeckeOrdinary`: trivial central subgroup, trivial characters, identity
automorphisms and isometry, and a height parameter space that is a
singleton of volume one.

## Comparing the two compressions

Fix a pair $a$ of spectral labels. `HeckeJoint.main_trace_ordinary`
first compares the traces at each height parameter $p$.

* **The action.** Since the character $\xi$ is trivial, `Datum.action`,
  the twist of the canonical right action by $\xi$, equals the canonical
  right action itself (unfolding `characterTwist_apply`).
* **The selected space.** Substituting this equality in the selected span
  of `NormalizedDiscrete.mainSpace` gives exactly the space attached to
  `J.ordinaryParts` for the same pair. The Lean proof generalizes the
  representation before substituting, since the selected parts depend on
  it together with its norm-preservation proof.
* **The test.** By `Datum.test_apply` the normalized test is
  $\det(\theta_a)^{-1}\,\mathbf e(-\langle H(g),p\rangle)\,f(g)$. The linear
  automorphism $\theta_a$ of the height space is the identity, so
  `centralDeterminant_one` makes the determinant one. The parameter space
  is a subsingleton, so $p=0$ and the Fourier factor is one. The test
  therefore equals the level test $f$.
* **The operator.** The integrated operator `Datum.integrated` and
  `canonicalIntegratedAction` are the Haar integrals of
  $g\mapsto f(g)\,\rho(g)x$ for every vector $x$ by the two previous
  points, so they agree. The twisting isometry `B.U` is the identity, so
  its composition changes nothing.

Equal subspaces and equal operators give equal traces of the
compressions. The height integral of this constant trace is the same
trace because the parameter space has total volume one.

## Traces on fixed vectors and sums of labels

The level condition on $f$ (the second component of `f.property`) gives
left invariance of $f$ under the outside level subgroup
`CanonicalSelectedTrace.outside`. With this invariance and the translate
estimate, `CanonicalSelectedTrace.ordinary` applied to
`discreteTwistedTrace` shows that the compression is trace class and
that its trace is the sum, over all selected isotypic parts, of their
traces on the outside fixed vectors. `CanonicalSelectedTrace.term_eq`,
with the identity isometry and `CanonicalSelectedTrace.ordinaryCovariant`,
identifies `ordinaryTerm` with the same compression trace.

Finally, on any set of labels, summability of the norms of the
integrated main traces gives their summability (`Summable.of_norm`).
Replacing each summand by its equal compression trace preserves
`HasSum`. When the translate estimate holds for each label of the set,
replacing each compression trace by the equal `ordinaryTerm` gives the
asserted sum of `ordinaryTerm` over the set.
