# Elimination on the product space for the minimal Levi

Arthur, *A stable trace formula III*, §5, Corollary 5.2, pp. 71–73, removes local restrictions in the presence of two cuspidal places. At the minimal Levi this cuspidality is unrestricted, as used in §9, (9.1)–(9.2), pp. 128–129. This module constructs `ProductConditions` for that case. It separates a local algebraic step from the spectral and spanning hypotheses needed for the full identities.

## Local targets and pieces

`MinimalProducts H` has a distinguished block $b$ and an auxiliary place $a\ne b$. For single-zero spaces $K_v$ on $S$ and double-zero spaces $D_v$ with $D_v\subseteq K_v$ there, `localTarget` is $D_a$ at $a$, $K_v$ on the rest of $S$, and the whole space elsewhere. The block $b$ lies outside $S$, and $a$ belongs to the set $F$ where a double zero may be imposed. This permits a product space with a fixed parabolic component at the auxiliary place as in §5. No existence of such an auxiliary place is deduced here.

For each $v\ne b$ the piece maps $e_i$ take values in $X_i\subseteq H_v$. On each vector, all finite sums over sufficiently large finite sets of indices must reconstruct the vector. Each $X_i$ has a `ComponentCover` by its intersection with the target and parabolic spaces contained in $X_i$.

`Supports` adds local evaluations $\sigma_i$ satisfying `FactorsOn` and requires the same kind of cover of their common kernel inside $X_i$. For the difference comparison `supports_empty` takes no evaluations because the global rows are indexed by the empty type. For the stable comparison `supports_stable` uses `Lifted`, which assumes `OrbitalFibres` for the regular normalization, compatibility of the local ordinary orbital evaluations with $e_i$, and the kernel cover for their stable sums.

## Construction and elimination

Within each piece use $C=X_i$ for the cuspidal space. The detection condition for $C+N$ is then automatic and the four component covers of `OrbitalPiece` reduce to the two given covers. A finite union of the reconstruction sets suffices for a finite list. `localExpansion_of_pieces` now proves the expansion required by `conditions`. With all local cuspidal spaces equal to the whole space, $a$ and $b$ witness the two-place property on every product.

`restricted_eq` identifies the restricted space for a joint kernel $U$ with `globalDoubleZero` inside the intersection of the global single-zero space and $U$. Indeed the two-place space contains the global single-zero space even without a spanning assumption. For a finite set of blocks, `eliminate` applies `ProductConditions.eliminate` to a linear form $L$ vanishing on this restricted space. It assumes `LocalSpectrum` on each relevant parabolic space for compositions of $L$ with finite linear combinations of partial product maps. It concludes vanishing on

$$\operatorname{span}_{\mathbb C}(\operatorname{range}p)\cap U.$$

Reaching all tests in $U$ requires a spanning result or a covering argument over levels.
