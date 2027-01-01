# Iwasawa factorization at a rational point of a normalized chart

`Chart.normalized_iwasawa` gives a factorization of every geometric point
as a chart torus element, a chart image of a positive unipotent element,
and a member of the split stabilizer at a given rational apartment point
$v$. A generic cocharacter specifies positivity. The chart must be
normalized by Weyl words, and the residue characteristic and rank must
satisfy the stated Waldspurger bounds.

The argument combines the factorization at the origin from
`OriginChevalleyIwasawa` with the translations used for leading terms.
For a chart defined by words, take a signed Chevalley model. By the
integral root calculation in `OriginIwasawaProof`, the inverse image
of the stabilizer at zero contains all integral root elements.
Write $g'$ for the preimage of the given point under `atChart`.
Choose a torus point $s$ whose character valuations are given by $v$.
Applying `ContainsIntegralRoots.parabolic_mul` to $g's^{-1}$ gives
$b c$ with $b$ in the minimal standard parabolic and $c$ in the
inverse image of the stabilizer at zero. Hence

$$g'=(bs)(s^{-1}cs).$$

The first factor stays in the parabolic since $s$ centralizes the torus.
As in the proof of `ContainsIntegralRoots.ordered`, its limit under the
cocharacter belongs to the torus by genericity and maximality. Dividing
on the left by this limit gives a point of the dynamic unipotent group.
The second factor maps into the stabilizer at $v$ by
`Chart.conj_mem_splitStabilizer`.

Finally, `LeadingPositions.weylUnit` supplies the invertibility needed
for the pinned root maps and the reflection scaling comparison. By
`Chart.exists_scaled_words`, rescaling the root vectors gives a chart
defined by words. Its split bounds at $v+\psi$ are exactly the original
bounds at $v$ by `Chart.scaledExpansion_splitBound`. The torus map and
`atChart` are unchanged. Applying the factorization just proved at
$v+\psi$ therefore gives all three factors in the original chart.
