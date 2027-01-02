# The relative section for a twisted Levi in common torus coordinates

`LeviPinnedSectionStatement` puts together the standard inclusion and the actions on the dual groups of an actual twisted Levi inclusion \(S\subset M\subset G\). It is derived from Kaletha, *On L-embeddings and double covers of tori over local fields*, Amer. J. Math. **148** (2026), §6.2 p. 1280 and the proofs of Proposition 6.3.1 on p. 1282 and Lemma 6.4.3 on pp. 1283–1284.

The geometric input `LeviRootPartitionStatement` supplies the common maximal torus and root inclusion of §6.1. The root datum coordinates come from the two given inclusions after base change to a finite Galois splitting field. `IsLeviCompatibleBase` requires the simple roots of the smaller pairing to occur among the ambient simple roots as characters of the common torus. This expresses the condition used from an adapted choice of positive systems. Mere containment of Borels would not impose that condition. The result uses supplied pinned complex groups and `IsPinnedWeilSection` on each side. It works for any group `W` with a topology and continuous projection `q` into the Galois group. No surjectivity or continuity of multiplication on `W` is needed.

The closed inclusion `f` represents the centralizer of the displayed cocharacter in the ambient dual. Its vanishing roots are precisely the embedded Levi indices. On complex points it gives the continuous injective homomorphism `h`. The torus map `i` and its composite with `h` use the common cocharacter coordinates. The normalized simple-root maps also agree under `h`.

Write \(E\) for the Weyl inclusion, \(u=\sigma_{S,M}\) and \(v=\sigma_{M,G}\). The lifts `k` and `d` and the Weyl elements `u` and `v` are locally constant. The three twist and representative conditions state that `k` is the normalized lift of the internal twist, `d` is the normalized lift of `v`, and
\[
\sigma_{S,G}=E(u)v,\qquad n_{S,G}=h(k)d.
\]
Here `IsGaloisWeylTwist` specifies both the action on the torus and the representative. The continuous section `n` is the pair \((d(w)t(w),w)\) with `t` the ambient pinned section. Removing the ambient section recovers the pinned lift formula in matrix coordinates. Conjugation by `n` on the included group agrees with the action of the Levi section. The multiplication factor of `n` is a separate comparison.
