# Comparison for a specified maximal parabolic

Fix the realization and the two identifications of a maximal triple from `RationalRealization`. Write $e:X\to G$ for the chart, $a$ for the isomorphism of the literal Levi image with $M$, and $b$ for the isomorphism of the standard Levi with $M$ obtained using $e_x(y)=e(xyx^{-1})$.

## Normalized functors

`pointDecomp` uses the rational points of the multiplication isomorphism. `pointClosed` uses the closed immersions of the radical and parabolic. Write $r_q,i_q$ for `RepresentedParabolic.jacquetFunctor` and `RepresentedParabolic.inductionFunctor` on these images and $r_J,i_J$ for their standard counterparts. With the locally compact nonarchimedean structure on $G$, the module constructs natural isomorphisms
$$
a^*r_P\simeq r_q e^*,\qquad e^*i_P\simeq i_q a^*,\qquad
b^*r_P\simeq r_J e^*,\qquad e^*i_P\simeq i_J b^*.
$$
For the literal images, apply the normalized functor isomorphisms in `GroupTransport` to the three membership equivalences. For the standard pair, first use the same argument with $e_x$. The action of $e(x^{-1})$ defines `innerNatIso` from $e_x^*$ to $e^*$ because equivariant maps commute with this action. Apply the rational Jacquet functor to this correction, and use its inverse on the output of induction. Thus both pairs refer to the same ambient pullback. For induction on spaces in universe $v$, the output lies in `max u v`.

## Occurrence

`tensorAction` pulls the external tensor on $\mathrm{GL}_k(E)\times H$ back by the given product coordinates. `PointOccurs` and `StandardOccurs` require irreducibility of its pullback by $a$ and $b$, respectively, and realization as a quotient of a subrepresentation of the corresponding rational normalized Jacquet module of $e^*\pi$. These internal definitions express `ClassicalLevi.Occurs` in the two rational coordinate systems. They use the subquotient convention of `WeylBranchPieces`, without a semisimplicity hypothesis.
