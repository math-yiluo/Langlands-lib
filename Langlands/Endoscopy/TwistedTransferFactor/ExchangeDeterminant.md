# Moving determinant of a two-factor exchange

`ExchangeDeterminantStatement` compares the fixed dimensions and moving determinants of a linear exchange and its two-step action on the first summand. If the latter action fixes a space of dimension $r$, the fixed dimensions agree and the moving determinant of the exchange is $2^r$ times that of the composite.

Let $F$ be a field of characteristic zero and $U,V,W$ finite-dimensional $F$-spaces. In coordinates $U\simeq V\times W$ take $a(x,y)=(fy,gx)$, with $f:W\simeq V$ linear and $g:V\to W$ linear. Put $b=fg$ and $r=\dim\ker(1-b)$. The [moving determinant](../SimultaneousTransfer/AlgebraicOrbit.md) means the determinant of $1-a$ on $U/\ker(1-a)$ and likewise for $b$. The identity includes the case where this determinant vanishes.

This is a derived linear algebra identity for `SimultaneousTransfer.movingDet`. It measures a difference of normalizations in split descent. KS §3.3 writes $G^{\delta\theta}$ for the **connected** fixed group and $T_\delta=\operatorname{Cent}(G^{\delta\theta},G)$ for its centralizer, a maximal torus for a strongly twisted regular element. KS §4.5 takes the determinant of $a-1$ on $\operatorname{Lie}(G)/\operatorname{Lie}(T_\delta)$. Replacing $a-1$ by $1-a$ has no effect on the absolute value. Changing the subspace divided out can affect it.

In the regular split exchange with ordinary fixed Lie algebra $\ker(1-b)$ toral, the two copies of this Lie algebra in the ambient torus give vectors $(x,gx)$ and $(x,-gx)$. On these spaces $1-a$ acts by zero and by two respectively. The quotient by the fixed space retains the latter directions, giving a factor $\sqrt{|2|_F^r}$ after taking the square root of the absolute value. KS removes both spaces. For example, on two copies of the multiplicative group with inverse exchange the ordinary norm has $r=1$. The KS numerator is one, whereas the fixed-space numerator is $1/\sqrt{2}$ over $\mathbb Q_2$. The linear statement itself makes no regularity assumption.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 for the ambient torus and §4.5 p. 46 for the discriminant on its Lie quotient, compared here with the fixed-space convention.
