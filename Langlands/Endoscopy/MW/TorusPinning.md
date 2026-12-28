# Recovering the pinned outer action from the dual torus

In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, the paragraph following (1) prescribes a pinned
Galois action up to inner automorphisms and identifies the Levi on the
endoscopic side. `Langlands.Endoscopy.MW.TorusPinningStatement` gives a
criterion for recognizing such a pinned action in a matrix representation.

Let $D$ be a based root datum and let $R$ be a closed embedding of its
canonical complex dual $H$ into $\mathrm{GL}_n$. Suppose a matrix $g$
normalizes $R(H(\mathbb C))$ and $a$ is a based automorphism of $D$.
Assume that conjugation by $g$ acts on the image of the canonical dual
torus on complex points by `dualAction D a.val`. Then there exists
$y\in H(\mathbb C)$ such that conjugation by $R(y)g$ implements the
pinned lift `dualPinnedAction D a` on all of $R(H(\mathbb C))$.
The correction can thus be taken in the represented group even when
the initial comparison only specifies the action on the torus.
