# The proper family for ordinary and pinned $GL_2$ over $\mathbb Q$

`GLTwoFamilyStatement` specializes the geometric indexing in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. It is a derived assertion about the measured Borels and the rational conjugacy classes used in `ProperFamily`.

There is one choice of `GLTwoBorels` with the following properties. Write $L$ for the rational Levi image of its upper Borel, $\Gamma$ for the rational points in the adelic group and $w$ for the exchange matrix. Then $L\ne\Gamma$, $w\notin L$ and every rational normalizer element lies in $L$ or $Lw$.

For **every** normalized discrete datum on this group with trivial twisting character and with automorphism the identity or `GLTwoTransfer.pinned`, a `ProperFamily` exists with index `Unit`. Its sole member has rational Levi image $L$ and the adelic unipotent image of the upper Borel. Thus the covering property of the family accounts for all proper rational Levi images up to rational conjugation. The transports in that family use the actual representatives of the regular twisted classes. This assertion concerns the geometry, leaving the height determinant and the spectral trace to separate calculations.
