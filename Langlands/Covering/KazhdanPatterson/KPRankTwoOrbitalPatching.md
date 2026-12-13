# Patching local orbital transfers in rank two

`KPRankTwoOrbitalPatchingStatement` is the implication from [affine](KPRankTwoAffineTransfer.md), [split](KPRankTwoSplitTransfer.md) and [nonsplit](KPRankTwoNonsplitTransfer.md) local transfer to [full orbital transfer](KPRankTwoOrbitalTransfer.md). The theorem `kpRankTwoOrbitalPatching` proves the implication. It uses no representations. The three local existence assertions are hypotheses.

## Compactness on invariant parameters

For a compact set $C$ in the linear group, consider all $x$ for which $y=g^{-1}x^n g$ belongs to $C$ for some $g$. Their parameters $(a,d)=(\mathrm{tr}(x)/2,a^2-\det x)$ lie in a compact subset of $a^2-d\ne0$.

To see this, scale by $t\ne 0$ so that $t,r=t\,\mathrm{tr}(x),s=t\det x$ lie in the closed unit ball and one equals $1$. Impose the two closed conditions

$$
s^n=t^n\det y,\qquad
\mathrm{tr}\left(\begin{pmatrix}r&1\\-ts&0\end{pmatrix}^{n}\right)=t^n\mathrm{tr}(y).
$$

The second follows from the trace recurrence for matrix powers since the displayed matrix and $tx$ have the same trace and determinant. On this compact set of quadruples $(t,r,s,y)$, the value $t=0$ would force $s=0$, hence $r=1$. The displayed matrix would then be idempotent of trace one, contradicting the second equation for positive $n$. Thus the parameters recovered from $r/t$ and $s/t$ form a compact image, and $s\ne0$ by the determinant equation. This normalization works even above singular powers.

## Gluing

`OrbitalPatching.match_of_local` applies to any lift of the power map and any function on the cover vanishing off the preimage of $C$. Outside the compact parameter set the zero test works because every conjugate of the lifted element projects outside $C$. Matching at a parameter depends only on the restriction of the linear test to that fiber. Indeed the trace and determinant are conjugation invariant, so the two ordinary orbital integrands agree on the quotient for every measure.

The proof chooses a finite clopen cover of the compact parameter set subordinate to the given neighborhoods. Starting with zero, it replaces the test on each clopen preimage by the corresponding local test, using `SchwartzBruhat.cutoff` on the preimage and its complement. At every step the test remains Schwartz–Bruhat and matches throughout the union already covered and outside the compact parameter set.

This internal reduction comes from applying this construction to `KPRankTwoMatching`. Take $C$ to be the projection of the closed support of the covering test. Multiplication by a coefficient preserves the projection, so the anti-genuine average vanishes off the required preimage. The local hypotheses cover every parameter by splitting according to the slope and the square class of $d$.
