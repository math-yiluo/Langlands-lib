# Central translations over prescribed semisimple sets

This module applies the central translation identity on the invariant and stable quotients to the nonarchimedean geometric distributions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 and I.5.1–7. The geometric support condition is the one implemented by `sourceOver` and `stableOver` in `SemisimpleSupport`. All support sets for auxiliary distributions are downstairs.

## Translation of support

Let $z$ be a central point on the source and $w$ a central point on the auxiliary target, with projection $\bar w$. The transpose of pullback $f(x)\mapsto f(zx)$ moves support forward by multiplication by $z$. `sourcePush` and `stablePush` restrict these transposes to the prescribed support spaces over $O,N$, with values over $zO,\bar wN$. The source translation assumes agreement of the chosen neutral Haar measures. On the target the proof uses surjectivity on rational points to see that $\bar w$ commutes with all rational points, and descent of equality of the twisted adjoints to identify semisimplicity downstairs.

More precisely, translation moves a finite set of representatives to a finite set covering the translated support because it commutes with twisted conjugation. It sends $vs$ to $v(zs)$ with the identical commuting unipotent element and with unchanged twisted adjoint at the semisimple part. A raw test vanishing over the new support thus pulls back to one vanishing over the old support. The stable translation is surjective on these spaces by applying the translation by $w^{-1}$ and checking composition on every regular evaluation.

## Transfer

`Carries L N O` says that the transpose takes distributions over $N$ to distributions over $O$. `carries_of_realizes` proves this for a component of simultaneous transfer using the clopen projections and the hypotheses `SemisimpleSets.Realizes` for a finite set of parameters in a zero-dimensional Hausdorff space.

If $L$ satisfies the transfer equations on a determining family of rows, `Compatible.carries` deduces the same support assertion over $\bar w N,zO$ from the original one and `CentralCompatibility`'s relative factor and matching hypotheses. Indeed every stable distribution over $\bar wN$ is the translate of one over $N$. `Compatible.supported` and `Compatible.measured` then give

$$L^*_{\bar wN,zO}\, P_w^* = c(w,z)\, P_z^* L^*_{N,O}$$

on the prescribed spaces, first in coordinates and then with the dual Haar lines. Here $c$ is the ratio of translated to original factors. The result applies to semisimple sets for which the original support assertion holds, including empty sets.
