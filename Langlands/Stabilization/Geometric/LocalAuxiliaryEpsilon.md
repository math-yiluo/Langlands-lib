# Gluing stable auxiliary germs

This is a local step toward Arthur, *A stable trace formula III. Proof of
the main theorems*, §3, (3.2′) and (3.9). It takes place in the model of
`LocalAuxiliaryHeight`, with a supplied height and the character of the
auxiliary kernel. A comparison with the full logarithmic height and with
the character on the inverse image of the prescribed centre is separate.

Let $S$ be a subspace of the source orbital quotient and $I$ a linear map
from the dual of the stable orbital quotient to the source dual.
`exists_epsilon` assumes finite dimensionality of the local stable test
quotients, a `TargetLevi` in characteristic zero and the following data.

* `Expansion` means that near each parameter, on the common regular locus,
  evaluating $I$ at the regular orbital distribution on $f\in S$ gives
  the same scalar as first applying the Shalika projection at that parameter.
* The compact modification `m` is admissible on $S$. Its row `Sr` agrees
  with the given regular evaluations of $I$ and the nonzero values of its
  row `Shat` have parameters in a compact set for each $f$.

These are hypotheses about the local distributions. Their verification for
particular weighted differences and the descent for cuspidality are outside
this construction.

## Construction

`glue_compact_on` uses `AuxiliaryCentre.exists_interpolant` to represent the
projected values near each parameter $c$. Add the slice of `m.θM f` at
the height of $c$. By local constancy this corrects all the values in a
neighbourhood of $c$. By `add_eval_θM` these corrected values are `Shat`,
so the compact bound allows `glueEvaluations` to patch them by clopen cuts.
The bound and the resulting agreement are required only on a supplied
family of common regular indices, which can restrict the heights.
`glue_compact` takes the whole common regular locus.

`StableRestriction.eq_of_eval` and stable separation imply uniqueness of
the resulting compact class. Applying this to sums and scalar multiples
proves linearity of the compact map $e$. Subtracting `m.θM` from
`ofCompact` composed with $e$ gives the almost compact map $\varepsilon$.
Its common regular values are $I(\delta_i)(f)$.

## Singular evaluation

`value` sums the values of a distribution on the slices. For a distribution
supported at $c$, every other height gives zero by `wrong_height`. On
the slice at $c$, `extension` uses `AuxiliaryCentre.singular_iff`, the
regular equality and `Expansion` to obtain the equality at every such
distribution. Finally `value_eq` uses `geom_has_finite_support` and
`ClopenTests.supported_eq_sum` to place any stable geometric distribution
in the sum of the individual support spaces. Induction on that sum proves
finite support in the height variable and
$$
  \sum_y \delta(\varepsilon(f)_y)=I(\delta)(f).
$$
