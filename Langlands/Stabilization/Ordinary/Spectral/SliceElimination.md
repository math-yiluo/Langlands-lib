# Elimination for the two finite-level discrete comparisons

The module combines the arguments of Arthur, *A stable trace formula III*, §4, Proposition 4.2 and Lemma 4.3 (pp. 45–61), and §5, Lemma 5.1 and Corollary 5.2 (pp. 63–73). The conclusions are conditional reductions for the forms on a supplied finite level.

## Local comparison

On a central slice $A$ of a parabolic component, `LocalSpectrum D A L` requires a finite family of orbital forms whose joint kernel on $A$ lies in the stronger local space $D$. It requires an integral density for each form and a finite point evaluation formula for the given linear form $L$, all using a common transform of the test. The integral is over a preconnected locally compact group with an inner regular Haar measure. The character and its finite group translates and inverses supply the multiplier algebra input of `vanishes_on_slice`. The image of the transform must be closed under invariant elements of that algebra. The spectral parameter spaces, group and finite index types in this condition are in `Type`.

`LocalSpectrum.remove` applies `vanishes_on_slice` to the restriction of $L$ to $A$. If $L$ kills $A\cap D$, it kills the joint kernel. The Fourier argument therefore gives vanishing on $A$. This uses the direct integral proof in `OrbitalComparison` for the role of (5.2) and (5.5).

## Product spaces

`ProductConditions` specifies a product $p$, a condition on tuples (for instance support in the auxiliary parabolic component and two-place cuspidality), and a family of rows. It records the auxiliary and intact blocks, the subspaces and sets of places in `TestRestrictions`, and the comparisons of the intermediate local requirements $J_v$ with the stronger $D_v$ and weaker $K_v$. In particular $J_a=D_a$ at the auxiliary place. Its `split` condition is the finite expansion of `RowElimination` preserving both the allowed tuples and the row identities. The product span is required to lie in the two-place space. `restricted U` takes the span of products in the intersection of the two-place, superscript-zero and $U$ conditions with a superscript-double-zero factor at some indicated place.

`Spectra` requires `LocalSpectrum` for each parabolic subspace and every partial linear form obtained by fixing a finite sum away from its block. The subspaces can be individual height slices. This yields `RemovePartial` and hence `eliminate_doubleZero`. The proof applies to sums in the kernel of the rows. It leaves one block intact, which can carry a joint infinite test.

## Discrete forms

`differenceForm` and `stableForm` pull the recursive slice forms back along `AdelicDiscrete.extend`. The former is endoscopic minus ordinary and the latter the quasisplit residual. `SeparationAt` collects the strip bound, representatives' real-part estimates, compatible action and multiplier estimate with proper Levi expansions. These are required only on the restricted space. Its constants and action may vary with the test.

* `difference_on_products` uses `differenceSliceAt_zero` and elimination with an empty family of rows. The resulting difference vanishes on the allowed product span at the specified parameter.
* `stable_on_products` uses `stableSliceAt_zero`. The rows are `DiscreteDomain.Model.stableRow`, the regular stable orbital sums evaluated on the geometric realization of the projected tests. Given the equality of the stably null space with the regular stable kernel, `unstable_eq_rows` identifies the joint kernel with `Model.unstable`. The conclusion holds on the intersection of that submodule with the allowed product span.

The module does not prove the input estimates, identify the orbital and discrete transforms, construct the local expansions, or prove coverage by the indicated products at enlarged levels.
