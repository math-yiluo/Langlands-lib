# Eliminating places by relative geometric descent

James Arthur, *A stable trace formula III. Proof of the main theorems*, Lemma 2.3, pp. 23–26, retains just the nonarchimedean places where the relative projection is an isomorphism. `distinguished V i` is this subset inside the type of places of $V$ for a group scheme map $i$. The projection `projectRelative` is dual to restriction on rational characters, restricted to the relative kernels.

## Descent coefficient

In a `DescentModel` the global and local Levi spaces are $a\le b$ and the centres are $z\le t$, respectively. The local relative space embeds linearly into $b\cap t^\perp$ and pairing against $a$ factors through the relative projection $\pi$. This last condition expresses the compatibility needed between the Euclidean realization and restriction of characters.

If $x\ne 0$ lies in $\ker\pi$, its image lies also in $b\cap a^\perp$. Thus the two summands defining `dDescent a z b t` have a nonzero intersection and the volume factor is zero. The argument allows $t$ to be strictly larger than $z$. Also $a=b$ would force the image to be zero, so the two Levi spaces differ.

`DescentModel.Input` separates the three calculations used on pp. 25–26. Their regular models are James Arthur, *On the transfer of distributions. Weighted orbital integrals*, Proposition 4.2 (4.5), p. 43 and Theorem 7.1 (7.1)–(7.3′), p. 62.

* For the difference of (7.2) and (4.5), the proper-group values agree by hypothesis. At $t$ their common coefficient vanishes.
* For (7.3) the proper-group stable values vanish by hypothesis. The reciprocal centre quotient order in (7.1) still multiplies a zero coefficient at $t$.
* For (7.3′), a necessary condition for a nonzero auxiliary value is equality of the Levi spaces. This contradicts the kernel calculation.

## Application to place factors

`LocalComparison.omitted` uses surjectivity to extract the nonzero kernel vector at any excluded finite place. At infinity it applies the assumed archimedean comparison. In the principal stable case the ordinary factor at the unstable place $u$ is zero, so the weighted input is needed only at $u$. In the invariant difference or auxiliary case one uses `False` for the principal predicate and compares at every place.

The theorem takes the compatible realization, the indicated descent inputs with proper-group comparisons, the archimedean comparison and surjectivity as hypotheses. It does not derive the distribution formulas or their extension to singular arguments.
