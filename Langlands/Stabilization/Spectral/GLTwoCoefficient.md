# Coefficient of the measured diagonal Levi of $GL_2$ over the rationals

`GLTwoCoefficientStatement` gives the rank-one calculation in the coordinates used by `leviDatum`. It is derived from the proper-class weight of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. Here the central factor common to the discrete terms is kept separate.

Assume `LeviHeightActionStatement`. Take any measured pair `b : GLTwoBorels` and any inducing parabolic over its induction datum whose rational Levi image $L$ equals that of `b.X`. Assume $L$ is proper in the rational group and every rational normalizer element lies in $L$ or $Lw$, where $w$ is the exchange. These are the geometric hypotheses available for the sole member of a family as in `GLTwoFamilyStatement`. Take a geometric twist given by the identity or `GLTwoTransfer.pinned`.

The associated `leviDatum` is proper and its rational Weyl group has order two. The twisted normalizer contains $1$ and $w$. Their determinants of the action minus the identity on the quotient by **ordinary** central heights are $0$ and $-2$, respectively. The class of $w$ is the unique regular class. Its coefficient is
\[
   |W(L)|^{-1}\,|{-2}|^{-1}=\frac14.
\]
This weight belongs to the proper sum before applying any common normalization of the test function.
