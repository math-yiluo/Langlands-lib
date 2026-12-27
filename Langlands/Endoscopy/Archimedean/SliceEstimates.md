# Paley–Wiener estimates for restrictions of Levi families

`SliceEstimatesStatement` connects the entire families in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.3, with the extension step for compact type matching toward IV.3.4 (2). Delorme–Mezo use separate Paley–Wiener extensions in §8.3 of *A twisted invariant Paley–Wiener theorem for real reductive groups*, following Lemma 9 in §8.1. The result here is a sufficient criterion for obtaining the requisite estimates from Levi character expansions.

Fix a finite set of Levi indices and a Paley–Wiener family $F$ on each. For a complex parameter subspace $D$, `PW.Levi.Characters.restrictions` consists of finite linear combinations of the functions

$$x\longmapsto F_m(v,p(x)),\qquad x\in D,$$

where $v$ is any elliptic distribution in the coordinate space at $m$. Evaluation uses its finite basis expansion. The map $p$ is a complex affine isometry into the twist space at $m$ satisfying $\|\operatorname{Re}p(x)\|=\|\operatorname{Re}x\|$. In particular it can include an imaginary translation and need not be onto.

One positive radius $t$ works for all these functions and all $D$ in all dimensions. Each function is entire on its subspace with the scalar Paley–Wiener estimates at $t$. The constants may depend on the function. The radius can depend on the original family.

Consequently, if a twisted trace on a `SliceChart` belongs to this span, and the closure of each subgroup similarity set contains the imaginary axis, the trace admits an invariant extension at each $s>t$ whose pullback lies in the block space. The chart supplies the real stability of $D$ and the reflection and polynomial lifting data. The criterion assumes the character expansion for this application.
