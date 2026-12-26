# Fixed-level transfers for invariant radius distributions

Arthur, *A stable trace formula I*, §10, pp. 141–142, sums (10.14) over proper elliptic data unramified outside the chosen set $V$. Each term uses the image of the test under transfer to the auxiliary group. The purpose of this module is to realize these inputs on the component test tuples of `InvariantTuple`.

## Sites and indices

An `InvariantInduction.Site` has an endoscopic setting, a discrete level and the full invariant formulas there. It includes a `DiscreteDomain.Model` for the geometric realization and its unstable subspace. `Site.Proper` removes the quasisplit principal class, in the sense of `DiscreteInduction.IsSelf`, from `Setting.EellOutside` at that level. `Site.classes` uses elliptic finiteness, admissibility and dense inertia outside $V$. `Site.weight` is the rational coefficient `Setting.iota` viewed in $\mathbb C$.

## Transfer at the common set of places

A `Link` identifies the target with the auxiliary group, central torus and character of the realized datum, and uses the source and target restrictions from `DiscreteRestriction`. In particular `places` identifies the place sets. `decrease` applies the derived dimension bounds and the principal datum criterion to obtain strict decrease in `Descent.inductionRank`. The parameter `shift` is nonnegative. Its interpretation as the shift of infinitesimal characters on p. 101 requires a separate comparison.

Under source coverage, lift a test to the source tensor space by a linear section. Apply `TransferData.transferAt` to its orbital class and take a linear section of the stable class map. The graph theorem gives `tensor_spec`, an `IsTransferAt` match with all the prescribed orbital normalizations. `representative` restricts the resulting tensor to the designated quasisplit component. The inclusion into tuples of tests has zero entries on the other components. The source restriction uses every component.

`Link.Rows` is a sufficient comparison hypothesis. On the selected strongly regular product rows, the source orbital evaluations vanish on the restriction kernel. On the target, simultaneous vanishing of those rows gives an unstable restricted test. Consequently a linear form annihilating the unstable space takes the same value on any matching target as on the chosen representative of the restricted source. `eval_match` proves this by `ProjectedTransfer.Compatible.eq_of_match`.

The construction uses the transfer hypotheses, restriction and coverage properties as inputs. It neither proves those properties nor assumes that the recursive residual distributions are stable.
