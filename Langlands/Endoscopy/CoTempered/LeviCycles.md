# Transfer from the signed cycles and the residual group

`LeviCyclesStatement` is a conditional reduction of the normalization
of paired extensions in AGIKMS, *Local intertwining relations and
co-tempered A-packets*, §1.10 and Lemma 6.3.1. It uses the single-cycle
orbital comparison in `Tempered.CycleFactorTransferStatement`. The
reduction applies to a signed permutation of any number of GL blocks.
The cited lemma concerns the maximal case.

Fix `R`, the presentation `p`, countability data `F`, block twists `U`,
a signed permutation $w$, a representative $s$ on the residual parameter,
and a group element $\epsilon$ satisfying `Tempered.ResidualComponent`.
Assume the lifts act as prescribed by `SignedLifts`, the group twists
are involutions on occurring labels, and the residual packet satisfies
ECR2 with pairing constant on occurrences of the same label.

## Hypotheses on orbital comparison

`LeviCycles.Formula` has three parts.

* `Blocks` gives cyclic coordinates for the inverse permutation acting
  on positions. Each cycle has one label and its total sign is the sum
  of its flips. The source and target orbital families `O` and `E` use
  rational classes with their centralizer measures and weights.
  `HasSingleTransfer` is assumed for each cycle, with the Haar measure
  and the ordinary or twisted trace on the single block of that label.
  It includes the chart, the centralizer and transfer factor comparisons
  and existence of a matching target with the indicated value for each
  single-group test. The target distribution factors on tensors in
  the chart $\beta$.
* `Residual` supplies source and target distributions indexed by
  $\delta$. For a supported residual test it gives a matching finite
  sum of connected tensor tests with equal orbital values. For sums of
  size other than one it also requires the corresponding `TensorRelation`.
  In the even orthogonal case each source distribution depends only
  on the component of determinant prescribed by $s$.
* The full source and target orbital distributions are indexed by $\xi$.
  On the indicated products their values are obtained by applying the
  same linear functional $\Lambda_\xi$ to functions of the GL orbital
  indices and $\delta$. These functions multiply the GL product orbital
  sum by the residual orbital value. The source formula uses the
  $\epsilon$-shifted test of `LeviProduct.source` and requires only
  tensors of invariant label tests. The target formula uses the product
  chart and an arbitrary residual target test. The **full paired
  normalization** is assumed for equality at all $\xi$ when the target
  is a GL test times a finite sum of connected residual tensors.

The conclusion is `F.ProductIdentity U w s`, including compatibility with
the determinant twist and the trace identity on every GL test. The
statement leaves the product formulas and the full normalization as
inputs. In particular it does not infer a spectral normalization from
the equality of orbital integrals alone.
