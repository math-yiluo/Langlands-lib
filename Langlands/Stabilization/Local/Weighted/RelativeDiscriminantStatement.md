# A common relative discriminant near an equisingular point

`RelativeDiscriminantLaws` supplies the local discriminant comparison used in Mœglin–Waldspurger, volume 1, II.1.7(4), p. 199, with the normalization of II.1.2, pp. 185–186. Fix a twisted Levi embedding $j$ and an equisingular point $p$. The inclusion of the identity component of the represented ambient centralizer of $j(p)$ factors through the Levi.

Write $A_y$ for the action of $j(y)$ on the radical Lie algebra. Use the normalized absolute value of the field to set

$$m(y)=|\det A_y|_F,\qquad J(y)=|\det(1-A_y^{-1})|_F.$$

There is a neighborhood of $p$ on which both functions are constant. In that same neighborhood, for **every** Jordan decomposition $y=u s$ in the sense of `ParabolicHeights.Jordan` with the given base chart, one has $m(s)=m(p)$ and $J(s)=J(p)$. In particular the discriminants used to normalize the two orbital integrals satisfy

$$D_G(j(s))^{1/2}=m(p)^{1/2}J(p)\,D_M(s)^{1/2}.$$

The quantifier over decompositions comes after the neighborhood. No continuity of a choice of semisimple parts is assumed. This is the relative factor in the quotient formula of `LeviDisintegrationLaws` and the fixed scalar required in `MeasuredLocalityLaws`.
