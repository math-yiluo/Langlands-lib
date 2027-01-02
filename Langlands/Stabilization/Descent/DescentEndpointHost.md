# The host step with the prescribed comparison endpoint

`DescentEndpointHostStatement` supplies the geometric part of
`DescentSimultaneous.Steps.host` conditionally on the covering, support,
change of places and localization data. It uses the order of MW VI.5.8,
pp. 703–704, and the reduction of VII.3.3–7, pp. 790–794. The system at a
level and the nonstandard presentations use the same coefficient universe,
as in `CoveringApplication`.

Fix the presentations $M$ of the induction and the measured identity
charts $J$. `DescentEndpointIdentityStatement` supplies a single selection
$N$ realizing $J$ before varying the field, host or level. A non-inner
host $C$ uses the following inputs.

* At every admissible level $V$, `ChartLevels` uses exactly
  `B := C.level V hr`, its parameter system `B.P` and its selected index
  `B.j`. It requires root comparison, inner exclusion, support data and
  `ChartData` for some centralizers, split models and characters at this
  level. The outside-place data `R V hr` are the ones used for enlargement.
* Since `(B.C.input B.j).X = C.X` by `C.host`, the hypothesis
  `M.Below (DescentRank.limit C.X)` is the required comparison input
  at `B.j`. Only the designated identity charts of $N$ are used at the
  inner occurrences. `DescentEndpointApplicationStatement` thus yields
  `GoodComparison C R`. In particular the same-cost comparison is used
  only on the nonparticular side after it has been established.
* `Enlargement` supplies the change of places in VII.2.5 (i), p. 787,
  with the two splitting formulas. Proper comparisons are obtained from
  `H.Prior C.X`. `DescentEndpointPlacesStatement` removes the goodness
  restriction in `DescentResidual.Reduction.away`.

`Localization` is required at every host. For an inner host the `away`
implication has a false antecedent, so this reduction needs neither
`ChartLevels` nor `Enlargement` there. The separate comparison of inner
occurrences used inside a non-inner system is the direct comparison above.

The conclusions give `Reduction` at all levels, `C.FiniteResidual` and
`C.Reduced`, retaining the exceptional classes for the spectral step.
Supplying the spectral inputs for `C.situation` then gives precisely
`Host.Premises`. The statement neither supplies those spectral inputs
nor uses an equality on the remaining exceptional classes.

For example, take `host` to be `DescentEndpointHostStatement` with its
six initial inputs supplied, `H` the family of hosts, and `cost` the
factorization field of `Steps`. Suppose `levels` provides the choice of
`R` and the three geometric inputs for the given realization and family
member, and `spectral` provides the final implication from reduction and
finite residual to the spectral inputs. The resulting term for `Steps H M`
uses the very same `below` and `prior` as the host field.

```lean
  obtain ⟨N, hN, applyHost⟩ := host M J
  refine ⟨?_, cost⟩
  intro F _ _ C hC below prior
  obtain ⟨R, loc, enlarge, charts⟩ := levels N hN C hC prior
  exact (applyHost H C R below prior loc enlarge charts).2.2.2.2 (spectral C hC prior)
```

In particular, the argument selecting $N$ does not consume any
comparison at the current cost. The factorization field still has to
be supplied for every cost, including zero.
