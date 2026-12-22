# A fixed cutoff for the ordinary discrete trace

Arthur, *A stable trace formula III*, §4, pp. 49–50, applies a multiplier
estimate to convolution powers and then passes to a single infinitesimal
character. This module separates the estimate from the limiting argument.

## Tests and error

For a point $x$ of the Hermitian strip of real width $r\ge 0$ and a real
number $k$, `Multiplier.nonempty_selection` constructs a `Selection x k`.
It chooses a positive support radius $N$, an invariant test $a$ whose
transform peaks on the orbit of $x$, and tests $a_n$ for $n>0$. Their
support radii are bounded by $nN$ and their transforms are
$\widehat a^{\,n}$. The same cutoff works for all $n$. Beyond it, throughout
the strip, the transforms have norm at most $\exp(-2kN)^n$. This follows
from `HermitianStrip.peak` and `HermitianStrip.powers_tail`.

Fix any larger or equal cutoff $R$. Suppose a complex error on tests of
support radius at most $M>0$ is bounded by $C\exp(kM)U$ whenever $U>0$
bounds the transform on the strip at imaginary norm at least $R$.
For $k>0$, `Selection.error` shows that the error on $a_n$ tends to zero.
It substitutes $M=nN$ and applies `error_limit`.

## Finite sums of traces

`DiscretePowers.truncated` sums `discreteAt` over a finite set of radii $S$.
The operators realizing the transforms of $a_n$ on a common level may be
chosen separately. `power_limit` compares their traces to iterates of the
first operator via `discreteAt_eq_of_power`. The scalar laws and the peak
on the strip then give `slice_limit` at each radius. The strip bound is
required on the original nonzero slices. `truncated_limit` sums these
limits and uses the compatibility of radii with the common labels. If $S$
contains the radius of the chosen label, only that radius can contribute
to its slice.

`comparison_limit` allows any complex expression $B(g)$ in the multiplier
test $g$ satisfying the above error estimate for its difference from the
truncated ordinary discrete trace. It concludes that $B(a_n)$ converges
to the selected ordinary slice. Both $S$ and $R$ are fixed throughout the
limit. The result assumes common parameter representatives, the strip
bound, the local scalar laws and the level estimates. It does not establish
the exponential estimate or identify $B$ with an endoscopic or Levi term.
