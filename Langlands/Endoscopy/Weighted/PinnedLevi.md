# Fixed representatives and geometric central shifts

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.1.8, pp. 11–12, use representatives of elements of the fixed Weyl group and the inclusion of the endoscopic Weyl group in that group. This module specializes the construction to the Levi for the translations in II.4.7(5)–II.4.8, pp. 308–309. It derives the normalizer lifts in `ClassQuotient` from a comparison on characters. The centralizer interpretation comes from I.3.1(9)–(10), pp. 55–56.

## Input on the two tori

Fix a target `PinningClasses` with pinned torus $U$. The structure `PinnedLevi` takes an affine group $L$ with split pinning and torus inclusion $j_L:T\to L$, an ambient group $G$ and a morphism $i:L\to G$. Write $\eta,\theta,\tau$ for the given automorphisms of $L,G,T$. We require $\theta i=i\eta$ and $\eta j_L=j_L\tau$. The `TitsAction` for $\eta$ gives a permutation of simple roots and a Weyl group automorphism, compatible with the simple reflections and their pinned lifts, and preserves torus points. For a commutative group scheme $A$ we use $k:A\to T$ with $\tau k=k$ and $k^*a=0$ for every simple root $a$. The map $\lambda:X^*(U)\to X^*(T)$ is injective with image the $\tau$-fixed characters. Thus `source` has torus map $i j_L$. No identification of $L$ with a centralizer is needed for this construction.

`Comparison` asks that for every target root $\alpha$ there be a Weyl element $w$ of $L$ fixed by the specified Weyl automorphism, with $w\lambda=\lambda s_\alpha$ on characters. This is the part of the inclusion in I.1.8 used here.

## Lifting the comparison

`canonicalTitsProduct` supplies a section $N$ given by products of pinned lifts along any reduced word. Choose a reduced word for $w$. Permuting its letters by the simple root permutation gives a word for the same $w$, hence another reduced word since the lengths agree. The action of $\eta$ carries the product of the lifts to the product for the permuted word. Thus $n=N(w)$ is fixed. Its action on characters is $w$ by `titsWordComparison`.

Let $e$ be the torus automorphism induced by conjugation by $n$. The convention for `weylAction` gives $w=(e^{-1})^*$. Each simple reflection subtracts a multiple of a simple root, so $k^*$ is unchanged by each letter and hence by the whole word. Since $T$ is split, equality of these pullbacks gives $e^{-1}k=k$ as morphisms. This proves `representative`.

For the actual lift in `lifts` take $i(n^{-1})$. It is fixed by $\theta$, conjugates $i j_L$ through $e^{-1}$, and fixes $i j_L k$ pointwise. In the convention of `PinningClasses.reflections`, the target torus map pulls characters back by $s_\alpha$. Thus the last lift equation is exactly the character comparison.

## Application

For `exists_shifts`, take $G$ affine and $K$ algebraically closed with a Hausdorff topology. Assume `Comparison`, a `StableProjection` and a `CentralMotion` for the given twisted spaces, semisimplicity in all matrix representations on the designated locus and continuity of every regular evaluation on the target group coordinate. Choose a field embedding $F\to K$ from a topological space with field structure, and finite split coordinates on $A$ and a second torus $A'$. The target motion on geometric points must be realized by $j':A'\to U$ in those coordinates. The matrix $m$ must satisfy $k^*\lambda=m^*(j')^*$ in coordinates. Supply a finite set containing the coordinates of the relative roots of $i j_L k$.

`ClassQuotient.exists_shifts` now applies with the lifts just proved and the continuous separating invariant and torality from `PinningClasses`. It gives geometric source representatives on all stable fibres and `CentralTorusShifts` for the centralizer of $i j_L k$, with the stable labels moved by the same matrix $m$. This establishes geometric transport under the stated data. It leaves the root comparison and the realization of the central motion as inputs.
