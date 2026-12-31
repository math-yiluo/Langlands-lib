# Assembly of the truncated spectral formula

`KernelSpectrum.packetReduction` proves `PacketReduction`. It assumes
`OrdinaryResolution` and `PacketEstimate`. The analytic estimate is used
for each ordinary projection, with the same cutoff system throughout.

## From explicit frequencies to shifted differences

For additive coordinates $Y$, a character $\chi$, and a polynomial $Q$,
write $D_{t,a}g(x)=g(x+t)-a g(x)$. The lemma `iterate_char_eval` proves
by induction that

$$
 D_{t,\chi(t)}^n(\chi\cdot(Q\circ Y))(x)
 = \chi(t)^n\chi(x)(\Delta_{Yt}^n Q)(Yx).
$$

Here $\Delta$ is `coordinateDifference` from `FiniteFunctionUniqueness`.
The calculation uses additivity of $Y$ and the character identity. The
right hand side vanishes for $n$ one greater than the total degree, by
`eval_pow_coordinateDifference_eq_zero`. The trivial character therefore
gives `PolynomialPart` for the zero frequency. For every other character,
choose a shift where its value differs from one and repeat that shift
with its scalar $n$ times. This gives a list allowed by `eliminate`.

All the differences commute since the group is abelian. They are also
additive, so concatenating two annihilating lists kills the sum of the
two functions. Induction gives the required list for the entire
oscillatory sum. `expansion_limit` now retains the error estimate on each
translated ray and the mesh limit unchanged, using $Y(0)=0$.

`limit_sum` shows separately that `HasSpectralLimit` is stable under finite
sums. Add the exponents for the polynomial parts at each shift and
concatenate the lists for the remainders. Add the limits along rays and
the limits of the mesh constants. The zero function covers the empty sum.

## Descent with a common weight

Fix a parameter of a `Fiber`. In `split_sum`, a tensor with second
distribution equal to the specified trace contributes its first
distribution to the weight. For a tensor $\overline{a(h)}b(f)$ with
proper first descent, $a$ belongs to the spanning set of `properTerms`.
For fixed $f$, add $\overline{b(f)}a$ to the residual distribution.
Its conjugated evaluation gives exactly the tensor. Induction chooses
the weight before $f$ and the residual distribution before $h$.
`fiber_split` applies this to the given decomposition. `asBlock` chooses
the weight at each parameter and retains the pairing, its continuity,
and the measured parameter space.

## Integration and support

Index the blocks by pairs $(i,j)$ with $i$ an ordinary projection index
and $j$ one of its finitely many fibers. For $h$ take the finite set of
ordinary indices supplied by `OrdinaryResolution`, together with every
fiber over them. Every omitted index is invisible, so its pairing is
zero pointwise for every $f$ by `PacketEstimate`.

In `truncated_sum`, conjugate the pointwise resolution of $h$ and
multiply by the weighted orbit of $f$. The two integrability hypotheses
allow `integral_finsetSum` first in the group variable and then in the
quotient variable with the cutoff. This identifies the truncated kernel
with the finite sum of the packet integrals. Applying `limit_sum` and
`expansion_limit` gives the sum of their spectral limits, which
`Finset.sum_sigma` identifies with the required integral sum over pairs.
