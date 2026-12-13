# The normalized numerator in a compact Cartan patch

Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 434–435 and 462, motivates bounding the numerator from an exponential expansion with nonpositive real rates. Here the local expansion and the rate condition are hypotheses. The normalization is derived from `HasCartanSliceNumerator` and the discriminant formula in `CartanSliceDiscriminant`.

Let $\mathfrak t$ be a $\theta$-stable Cartan subalgebra and assume ${}^0G=G$. Fix $k$ in the compact part of its Cartan subgroup. Write $g(x)=k\exp x$ and let $\alpha_i$ be the negative weights of the sorted slice basis. For any complex function $\theta$ on the group, `cartanSliceNormalizedNumerator` is

$$F_k(x)=e^{\rho(x)}\prod_i(1-\xi_i(g(x)))\,\theta(g(x)),$$

where $\xi_i$ denotes the adjoint eigenvalue on the corresponding weight line and $\rho$ is half the sum of positive weights for the same chamber, restricted to the real slice.

## Absolute value and regular set

`twice_cartanSliceRestrictForm_rho` computes $2\rho=-\sum_i\alpha_i$. The proof takes the linear forms of the sorted basis as a weight basis. Negating the nonzero weights pairs the negative and positive indices bijectively by the one-dimensional root space property. Independence of the weight basis for the same chamber then gives the formula for the given choice of $\rho$.

`norm_cartanRootCharacter_compactPart` restricts the continuous root character to the compact part. Its absolute value is bounded there, so positive powers give an upper bound of one and inversion gives the reverse inequality. The eigenvalue on the slice is $\xi_i(k)e^{\alpha_i(x)}$. Thus regularity excludes precisely $e^{\alpha_i(x)}=\xi_i(k)^{-1}$ for every negative index. By `norm_sliceProduct`, the norm of the product in $F_k$ equals the square root of the absolute discriminant times

$$\sqrt{\prod_i|\xi_i(g(x))|}=\exp\left(\tfrac12\sum_i\operatorname{Re}\alpha_i(x)\right).$$

Multiplication by $|e^{\rho(x)}|$ cancels this factor. Hence `norm_cartanSliceNormalizedNumerator` gives $|F_k(x)|=\sqrt{|D(g(x))|}\,|\theta(g(x))|$, also at singular points.

## A uniform estimate in the split variable

At $g(x)$ suppose `HasCartanSliceNumerator` holds with coefficients $\kappa_j$ and exponents restricting to $L_j$. In `cartanSliceNormalizedNumerator_germ`, substituting $z-x$ into this local formula gives a germ for $F_k$ at $x$ with coefficients $e^{\rho(x)}\kappa_j/e^{L_j(x)}$. In particular zero coefficients stay zero.

`exists_bound_cartanSlice_patch` assumes one finite exponent list for every regular $b\exp d$ with $b$ in the compact part and $d$ split, and $\operatorname{Re} L_j(d)\le 0$ at each nonzero coefficient. For $x=y+d$ with $y$ in the compact Lie algebra part, use $b=k\exp y$. The restrictions of the roots to split directions are real by `CartanAdaptedPositiveSystem`. The compact and split directions are subspaces, so `exists_bound_of_cartanExponentialTube` applies to the translated germs and the exclusions above. It gives one bound for all regular $k\exp(y+d)$ with $\|y\|\le r$ for some $r>0$ and arbitrary split $d$.
