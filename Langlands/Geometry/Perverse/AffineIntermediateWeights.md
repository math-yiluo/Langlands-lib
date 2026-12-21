# Weight bounds and purity under affine open intermediate extension

Let $j:U\hookrightarrow X$ be an affine open immersion of separated schemes of finite type over a finite field of characteristic different from $\ell$. Fix a complex embedding of $\overline{\mathbf Q}_\ell$ and $w\in\mathbf R$. For a middle perverse sheaf $K$ on $U$, `AffineIntermediateWeightsStatement` says that a weight bound $\le w$ on $K$ implies the same bound on $j_{!*}K$. It also gives the corresponding implication for $\ge w$ and thus for purity of weight $w$.

The statement applies to every `I` with `IsOpenIntermediate` for the restriction functor. This specifies a normalized presentation of the extension as the image of the map from the left to the right adjoint. The arithmetic weight predicates refer to the underlying bounded constructible complexes with their canonical Weil realizations.

This is Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Corollaire 5.3.2, p. 135, specialized to affine open immersions and expressed with real thresholds. Their first argument uses the upper bound on $j_!K$ and the lower bound on $Rj_*K$. The image inherits the former as a quotient and the latter as a subobject, using the respective weight bounds of Proposition 5.3.1.
