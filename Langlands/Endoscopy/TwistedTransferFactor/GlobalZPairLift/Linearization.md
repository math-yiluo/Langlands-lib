# The universal cocycle of a class extension

This is the crossed-homomorphism version of the coordinates in `Langlands.GroupTheory.CocycleSplittingAbelianization`. Let $c$ be a normalized cocycle of a finite group $G$ in $A$. In additive notation for $A$, the splitting module is $B=A\oplus I$, where $I$ is the augmentation ideal of the integral regular module. Its action uses the correction term `twist c` of `CocycleSplittingExtension`.

The universal cocycle $u$ is [`SplittingModule.symbol`](../../../GroupTheory/CocycleSplittingUniversal.md). It sends $(a,g)$ in the extension to $(a,\delta_{g^{-1}}-\delta_1)$. Reordering the summands in `symbol_mul` gives $u(xy)=\bar x u(y)+u(x)$ with $\bar x$ the image of $x$ in $G$. The values on $A$ and on the section $s(g)=(1,g)$ generate $B$ by `augmentationCocycle_sum`, proving `universal_ext`.

For a cocycle $f$ with abelian target $Q$ and action through $G$, define
$$
 L(a,i)=f(a,1)+\sum_{g\in G}i(g) f(s(g^{-1})).
$$
The restriction to $A$ is additive and $f(1)=0$. Therefore $Lu=f$. To check $L(gb)=gL(b)$, `linearize` uses `universal_ext` to reduce to $b=u(x)$. The two cocycle identities at $s(g)x$ agree after cancellation of $f(s(g))$.

Use the product topologies with $I$ and $G$ discrete. `continuous_universal` follows from the coordinate formulas. For `continuous_linearized`, continuity of $Lu$ implies continuity on $A$ by the coefficient inclusion. Continuity on $I$ holds by discreteness and the two summands add continuously.
