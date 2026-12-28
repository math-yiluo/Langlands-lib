# Haar integration above a coset

`CosetIntegralStatement` gives the change of measure needed after the Fourier projection in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4(1), p. 328.

Consider an exact sequence $G\xrightarrow{i}H\xrightarrow{q}D$ of second countable locally compact Hausdorff groups, with $i$ a closed embedding, $q$ continuous and surjective, and $D$ abelian. The Haar measures $dg,dh,\mu$ satisfy `LevelVolume`, the product formula on one compact open subgroup of $H$. Assume $dh$ is right invariant as well.

Fix $t\in H$ and a compact open subgroup $K\subset D$. Let $\Phi$ be continuous with compact support and vanish off $q^{-1}(Kq(t))$. Suppose every $x\in K$ lifts to some $z\in H$ satisfying $\Phi(hz)=\Phi(h)$ for all $h$. Then
$$
\int_H \Phi(h)\,dh=\mu(K)\int_G \Phi(i(g)t)\,dg.
$$
Indeed the quotient average is constant on $Kq(t)$ and zero elsewhere. This isolates the volume factor which cancels the inverse volume in `DualProjectionStatement`. No choice of a continuous section of $q$ is required.
