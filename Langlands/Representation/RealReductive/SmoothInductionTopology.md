# The smooth topology of normalized real induction

The space is `P.normalizedInductionSmooth σ ν` for a parabolic pair of a linear real reductive group, a Hilbert representation of the zero Levi and any complex exponent. In `Langlands.RealReductive.ParabolicPair`, `smoothInductionTopology` specializes `Langlands.Archimedean.coverInducedSectionTopology` to the identity cover. For a word $w$ in the **ambient** real Lie algebra it uses the seminorm

$$
 F\longmapsto\sup_{k\in K}\|D_w F(k)\|,
 \qquad D_X F(g)=\left.\frac{d}{dt}F(g\exp(tX))\right|_{t=0}.
$$

This choice includes words in the zero Levi directions. The local topology can be installed with `let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν`. The corresponding additive uniformity is `smoothInductionUniformSpace`.

This is a specialization of the compact derivative construction to the induction in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.3, printed pp. 17–18 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The paper describes natural seminorms without specifying this family there. Here $F(g)=f(g^{-1})$ converts its right translation convention to left translation, with inducing subgroup $MAN$ as in `Induction`. The coefficients in this construction have the Hilbert norm. No connectedness or inner type assumption is used.

`continuous_smoothInduction_iff` tests a family on the compact continuous function coordinates `smoothInductionWord`. The empty word makes compact restriction continuous and hence gives continuity of `normalizedInductionEmbed` by the bounded inclusion into Haar $L^2$. The compact restriction determines a section by compact-parabolic factorization, giving Hausdorffness. For the translated restriction $k\mapsto F(gk)$, smoothness in $g$ holds in the supremum norm by `hasDerivAt_coverTranslatedRightWord`, which conjugates each direction by $k^{-1}$.

The word embedding gives locally convex neighborhoods and continuous complex scalar multiplication. The finite basis word construction gives first countability and an additive uniformity. For unitary coefficients the complete space theorem for sections on a finite central cover applies, since the inducing action is isometric. Also under unitarity, `continuous_smoothInduction_iff_joint` identifies continuous parameter families with those having every right word jointly continuous in the parameter and the group argument. In one direction, restrict to a compact neighborhood in the group using `continuous_coverInducedSectionRightWord_on_isCompact` and evaluate there. In the other, restrict to $K$ and curry the joint map.
