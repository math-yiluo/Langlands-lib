# Paired Weyl monodromy on characters

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.3.6, 1.4.4 and 1.6.2, pp. 11–15, describes the regular semisimple centralizer as a torus twisted by pointed monodromy. The passage after Lemma 1.12.6, p. 25, uses this procedure for a pair of groups. Compare Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), the discussion following Remark 17.11, p. 174, on common monodromy on rational characters.

## A common action

Let $f=\psi^*:X_{B,\mathbf Q}\to X_{A,\mathbf Q}$ be the pullback on characters. Fix a group $D$ acting by automorphisms $a,b$ of the root data of $A,B$, with `ψ.ActsTogether (a d) (b d)` at every $d$. Fix a Weyl group isomorphism $e$ as in [the Weyl comparison](WeylComparison.md). Thus $w f=f e(w)$ and $a(d) f=f b(d)$ on rational characters.

`WeylMonodromyStatement ψ a b e` asserts that $e$ intertwines the [conjugation actions](../WeylAction.md) and that there is a unique group isomorphism
$$
 E:W_A\rtimes D\longrightarrow W_B\rtimes D,\qquad (w,d)\longmapsto (e(w),d)
$$
with the indicated coordinates and a commuting square for $f$ under `weylLift` on the two sides. Indeed, conjugation by $a(d)$ and $b(d)$ matches after transport by $f$, so faithfulness on rational characters identifies the Weyl elements. This is the compatibility needed for `SemidirectProduct.congr`. The square for the lifted actions follows by composition of the squares for the two factors. There is no need to impose finiteness on $D$ for these assertions.

## Field case

For a commutative group scheme over a field $F$, `HasWeylMonodromy a i π` says that under the integral identification $i$ of the split character lattice with the geometric characters, the actual action of $\mathrm{Gal}(F^{\rm sep}/F)$ is given by the weight maps of `weylLift a` composed with $\pi$. The representation is compared pointwise. No topology on $D$ is used.

`MonodromyToriStatement` takes two such identifications and homomorphisms $\pi,\rho$ whose Weyl components correspond under $e$ and whose $D$-components agree. Under the same hypotheses on $a,b,e$ as above, it asserts [compatibility of the two Galois actions](TorusRealization.md) with $f$. The square for each Galois element is the one for $E$ evaluated at its image under $\pi$. This formal implication makes sense even before imposing the torus condition. The geometric identification of centralizer characters, matching of pointed monodromy, and realization of the rational map on tori are separate issues. Neither statement identifies the integral character lattices of the two tori with each other.
