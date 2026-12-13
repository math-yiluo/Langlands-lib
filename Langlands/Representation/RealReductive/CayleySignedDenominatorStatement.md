# The signed Weyl denominators of a semiregular Cayley pair

`CayleySignedDenominatorStatement` uses the geometric hypotheses of `SemiregularOrbitalDescentStatement`. In the first Cartan only the root pair $\pm\alpha$ is singular at the common base point. The root is noncompact imaginary. The normalized root plane has $[U,V]=T$, $[T,U]=-V$ and $[T,V]=U$. The second Cartan replaces the $T$ direction by $V$. Put $K(Y)=Y-\operatorname{Im}\alpha(Y)T$ on $E=\mathfrak h\cap{}^0\mathfrak g$.

For the given positive systems and cover points $x,x'$, write $d$ and $d'$ for `realRootSign` times `weylDenominator` in the respective Cartans. The statement asks for a nonzero complex number $b$ and a smooth compactly supported complex function $D$ on $E\times\mathbb R$ with $D(0)\ne0$. For $(Y,t)$ sufficiently close to zero with $t\ne 0$, both arguments below must be regular and

$$
 d(x\widetilde{\exp}(K(Y)+tT))=t D(Y,t^2),\qquad
 d'(x'\widetilde{\exp}(\kappa Y+tV'))=b |t| D(Y,-t^2).
$$

This internal statement isolates the denominator calculation of `SemiregularOrbitalDescentStatement`. The square of the Weyl denominator is a signed discriminant by the opposite-root product in `CartanWeylDiscriminant` and the cover equation. The rank-one discriminant factors on the two axes are proportional to $\sin^2(t/2)$ and $\sinh^2(t/2)$. After division by the axial squares their power series match up to sign under $t^2\mapsto -t^2$. The remaining roots give a nonvanishing factor, related on the axes by the Cayley rotation in `NoncompactCartanRootCayley`. The real-root sign accounts for the absolute value on the split side. One can cut off a common local factor near zero without changing either germ. The module states this local comparison.
