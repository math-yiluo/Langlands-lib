# Proof of auxiliary inversion on almost compact classes

`almostAuxiliary` proves [AlmostAuxiliaryStatement](AlmostAuxiliary.md)
over a nonarchimedean local field of characteristic zero. In
Mœglin–Waldspurger X.3.5 (1), p. 1164, the epsilon class need only be
almost compact. We reduce the inversion step on p. 1165 to the compact
case by cutting this class into [slices](Weighted/SourceExtension.md) using the height
associated to all twist-invariant rational characters on the source.

## One height per row

For two geometrically conjugate points, extend scalars to the algebraic
closure. Evaluate a fixed character at the equality expressing twisted
conjugacy. The two factors from the conjugator cancel by twist invariance.
The morphism from the spectrum of the closure is faithfully flat and hence
epimorphic. Cancelling it gives equality of the character values over the
base field. Applying the logarithmic height formula gives equal heights.
By `normClass` every two rational points matching the same auxiliary row
are geometrically conjugate. We can therefore choose a common height $a$
for the representatives, taking zero for an empty row.

On test representatives, the orbital form at $i$ on the slice at $b$ is
its almost compact value times $1_{b=H(i)}$. Indeed, when the heights differ
a second cutoff at $b$ preserves the slice but kills this orbital form.
On an embedded compact test the cutoff at the orbital height preserves its
orbital value. Both identities pass through the quotient. Summing with the
matching coefficients $\Delta(p,i)z(i)^{-1}$ gives the compact restriction
and the identity `row_slice` for the whole row. Writing $B_p$ for
`almostAuxiliaryValue` and $B_p^c$ for `auxiliaryValue`, we have
$$
  B_p^c(\operatorname{component}_b x) = 1_{b=a} B_p(x).
$$
For a pair of rows, take one slice if their heights agree, or add the
two slices at the distinct heights. This proves `almostAuxiliaryRestriction`
even for rows from different auxiliary spaces of the same source.

## Recovery and separation

Fix a row detecting the compact constant term. At its height, slice both
the almost compact class and the embedded constant term. The proportionality
holds for these two compact classes at every row, since the same height
indicator multiplies each side. Both compact values are locally constant
by [`auxiliary_local`](AuxiliarySumProof.md) under `DescentLaws` and
`ExistsMatches`. The sliced denominator stays nonzero near the chosen
row, so cancellation gives local constancy of the multiplier there.
Thus `almostAuxiliaryRecovery` takes the proportionality as a hypothesis
for fixed classes. Existence of a common multiplier for all tests in key
hypothesis 1 is a separate problem.

Finally, `almostAuxiliarySeparation` uses `DescentLaws` and the simultaneous
transfer hypothesis `NonarchimedeanStatement`. Equality of all elliptic
values gives equality on each slice by `row_slice` and
[`auxiliarySeparation`](AuxiliaryDetectionProof.md) for compact classes.
Evaluate at each orbital index on the slice at its own height. The resulting
evaluations agree and `orbitalQuotient` gives equality of the almost compact
classes. The converse follows by applying each linear form to equal classes.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2 (2016), X.3.5, pp. 1164–1165,
`moeglin-waldspurger-2016-twisted-stabilization-2`, PDF SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
