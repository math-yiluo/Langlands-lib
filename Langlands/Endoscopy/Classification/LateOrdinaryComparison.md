# Ordinary comparison before late local unitarity

`LateOrdinaryComparisonStatement` is a conditional assembly of the
restricted discrete comparison in Arthur, *The Endoscopic Classification
of Representations*, Lemma 7.3.2 and (7.4.7)–(7.4.16), and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, §8.4, (8.4.1)–(8.4.10). It uses the point-group conventions
of `LocalIndex` and gives the result in the corresponding row
coordinates. In particular, the normalization at an endoscopic
factor of degree zero is governed by `TrivialEndpoint`.

For one assembly at positive standard degree the conclusion gives ECR2
in row coordinates and a `FixedStage` with `PlaceData` and `Expansion`.
For a local system, `OrdinaryPrior` assumes the data below for each
key in `GlobalCase`. The conclusion `L.row.EarlierInput` uses one
fibre for the earlier comparison and the finite discrete realization.

## Inputs

* `SimpleLifts.Assembly` specifies the blocks, localization and auxiliary
  places. `HeckeSetup` fixes the field, local point isomorphisms, tensor
  measure, embedding of cuspidal classes, smaller ranks, Hecke system,
  stabilization and analytic discrete data. In particular it requires
  the proper Levi sources on the indicated levels.
* `OrdinaryTests` requires the pair signs and `OddPairs`, auxiliary
  multiplicity and even-action conditions, point ECR1 and ECR2 at the
  distinguished and auxiliary keys, and the trivial endpoint convention.
  It also requires component choices and triviality of the outside
  coordinate on the variable place groups.
* `ArthurSpan` is a local transfer hypothesis. The vectors of all
  irreducible traces on identity-supported tests lie in the span of
  the corresponding vectors on tests admitting a matched tensor at
  the Arthur element. Its generators include the actual matching pairs
  for `E.E x (B.P x).sArthur`. This is stronger than testing on the
  members of one packet.
* The function \(O\) of the shifted global component is independent
  of the variable tests. If the distinguished packet is nonempty,
  \(O(0)\) must be real and positive. Values at other components may be
  complex. For each common class expansion and each joint test, the
  unweighted individual terms \(T(z)\) must be products of the specified
  local transfers, with unit common scale. `StableTest` requires matching
  at a level for the same tensor test and individual stable data for
  \(O(s_\psi+z)T(z)\). These include vanishing on inactive data, the
  isolated simple or supplementary comparison at the original datum,
  and the product dictionaries and convergent lower terms at the other
  data.

The use of a component-dependent \(O\) is a generalization of a common
positive outside scalar. The normalization absorbs the relative factors
in the distinguished distribution and leaves the Arthur matching at zero
unchanged. The hypotheses above include the arithmetic and analytic
construction of these inputs. The statement does not establish their
existence for arbitrary packet tables.
