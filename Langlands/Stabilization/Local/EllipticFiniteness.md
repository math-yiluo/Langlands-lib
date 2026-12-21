# Elliptic torus parameters with bounded ramification

`EllipticFiniteness.Statement` concerns the torus complex used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.5, printed pp. 1234–1236. It addresses the finiteness
argument after (1) by bounding the fibres of restriction to the
splitting field directly.

Fix a finite Galois layer $E/F$ with group $\Gamma$ and a based root
datum $D$ with finite order pinned twist $\theta$. The torus action
$\sigma$ of $\Gamma$ on $D$ commutes with $\theta$. Write $Q^\vee$ for
the integral span of the coroots in the cocharacter lattice. `Elliptic`
is the condition

$$
  (Q^\vee)^{\Gamma,\theta}=0.
$$

This expresses the absence of a split direction fixed by the twist
in the derived torus. One can test on the coroot span because an
invariant rational vector in the rational coroot span can be multiplied
by a common denominator to give an invariant integral vector there.
The coweight maps used in the test are the maps by which the dual
action precomposes a character. Inverting the acting elements leaves
the simultaneous fixed subspace unchanged.

Under this condition the set `SplittingFiniteness.bounded` is finite.
Its elements are classes for
$\widehat T/\widehat T^{\widehat\theta,0}\to\widehat T/Z(\widehat M)$,
with differential $t\mapsto t/\widehat\theta(t)$ modulo the centre.
On the splitting kernel their first component lies in $\widehat U$,
its image by $1-\widehat\theta$ in the dual torus is prescribed by a
single central homomorphism $a$, and the image in the dual sharp centre
is unramified off the places over a fixed finite set $V$. The precise
unit and idèle conventions are those of `SplittingFiniteness`.

The conclusion has no local finiteness hypothesis or condition on
decomposition groups. The separate comparison of these parameters with
elliptic relevant endoscopic pairs over a given strongly regular element
is needed for the application to those pairs in X.7.5.
