# The scalar quotient of a block centralizer

Let $\rho:\Gamma\to\mathrm O(V)$ have a presentation `D` by distinct
irreducibles of orthogonal parity as in `OrthogonalBlocks`. Write
$F=D.\mathrm{family}$ and $A=(\mathbf Z/2)^I$. The map `includeSpecial`
includes the special centralizer $S$ into the full centralizer $S^+$ of
$\rho$. The predicate `D.ActsBy g a` says that in the chosen block
coordinates, $g$ acts by $+1$ on each block with $a_i=0$ and by $-1$
on all other blocks.

`OrthogonalBlockQuotientStatement` asserts $\det_F z=0$ and gives a
commutative square of homomorphisms

$$
\begin{array}{ccc}
S & \hookrightarrow & S^+ \\
\downarrow p_0 && \downarrow p \\
F.\mathrm{SOEven} & \xrightarrow{F.\mathrm{evenMap}} & F.\mathrm{OEven}.
\end{array}
$$

Both vertical maps are surjective with kernel $\{I,-I\}$. Every element
of $S^+$ acts by a unique sign vector $a$. The right arrow sends it to
the class of $a$, and this rule together with commutativity determines
both arrows uniquely. Composing $p$ with the quotient determinant and the
isomorphism $\mathbf F_2\simeq\mathbf Z^\times$ sending $1$ to $-1$
recovers `parameterComponent`. No surjectivity of the determinant is
required.

This comparison joins the occurrence coordinates in §1.5, pp. 19–20,
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), to the
centralizers in Appendix E.1, pp. 195–197. It concerns the given
multiplicity-free orthogonal decomposition. A further refinement of the
centralizer, and triviality of representations on a central kernel, are
separate issues.

The sign description of `OrthogonalBlockCentralizerStatement` suggests
projecting sign coordinates to $A/\langle z\rangle$. The lemma
`occurrence_scalar_kernel` proved here computes the kernel of this
projection when `F.relations` is zero. It reduces membership in the span
of $z$ to the two possible coefficients in $\mathbf F_2$. In the sign
description these two vectors give the two scalar actions. The special
centralizer corresponds to $\ker\det_F$, where the same scalar relation
is imposed. Injectivity of `evenMap` from `Packet.evenComparison` gives
uniqueness on this side. The full square is stated here.
