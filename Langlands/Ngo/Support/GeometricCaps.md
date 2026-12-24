# From a product over a geometric point to equivariant cap lifts

This is a conditional reduction in the support argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.5–7.6, especially §7.6.1. It separates the product calculation on a single geometric fibre from the comparison with ordinary stalks of the family.

Write $F=\overline{\mathbf Q}_\ell$ and $R=\bigwedge_F V$. Let $c\colon H\otimes A\to A$ be a morphism of bounded constructible complexes over a scheme $X$. Suppose the endomorphisms $\varphi_t$ of $A$ commute with $c$ in the sense that $\varphi_t c=c(1\otimes\varphi_t)$. Let $g\colon (Y,y)\to (X,x)$ be a pointed map and $h\colon\operatorname{Spec} K\to Y$ a map from an algebraically closed field of characteristic different from $\ell$. Both underlying spaces of $X,Y$ are Noetherian. Assume the two indicated identifications of coefficient fibres along $g,h$. Assume also that $g$ is an open immersion or that pullback preserves the heart and the simple boundary condition (`PreservesHeart`, `PreservesSimpleBoundary`).

`pointTotal` is the direct sum of the spaces of graded unit maps at the point, with ordinary degree $m$ corresponding to source shift $-m$. `GeometricCapProduct` for the pullback of $c$ to $Y$ requires the following data.

* The total space for $h^*g^*A$ is a linear retract of $P\otimes_F E$ by maps $s,p$ with $ps=1$. Both factors are finite dimensional over $F$ and $P$ is a free $R$-module with compatible scalars. The projector $sp$ commutes with the generators acting on the first factor.
* For each $v\in V$ there is a class $a\colon\mathbf 1_Y[1]\to g^*H$ on this same base. Form the degree minus one operator at the point from $h^*a$ and the pulled back action using `capGenerator` and `pointCapMap`. After applying $s$, this operator on every graded piece agrees with multiplication by $\iota(v)$ after $s$.

`GeometricCapsStatement` asserts that for finite dimensional $V$ these assumptions give a finite dimensional total stalk of $A$ at $x$ and a compatible free $R$-action on it satisfying both `IsCapProduct` and `HasEquivariantCaps`. In particular, the degree minus one lifts commute with the pulled back endomorphisms. The product splitting, the calculation on the geometric fibre and the hypotheses on the pointed base remain inputs.
