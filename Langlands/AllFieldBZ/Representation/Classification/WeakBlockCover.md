# A Cartan cover with uniform bounds

Let $q:G\to G/Z(G)$ with $G=\mathrm{GL}_{n+1}(F)$ and write $t(m)$ for `WeakBlock.radial`. In `decompose`, the canonical valuation is compared with the discrete valuation via the ordered value group isomorphism. The chosen uniformizer then satisfies `Iwasawa.IsUniformizingElement`. Apply `Cartan.exists_cartan` and subtract the final exponent from the entire antitone tuple. This only multiplies the torus matrix by a scalar, as in `Langlands.Group.GL.CartanQuotientLawsProof`. The resulting tuple is normalized. The gap expansion `StrictCartanBound.normalized_eq_sum` gives the expression $q(a t(m)b^{-1})$ with $a,b$ integral invertible matrices.

`estimates` fixes a vector $v$ and smooth dual vector $\ell$. Take a principal subgroup $K$ from `WeakBlock.basis` inside both stabilizers. Compactness of the integral group gives finitely many representatives for its cover by left translates of $K$ (`reps`). For each $m$ let $E_m$ be the union over representative pairs $(a,b)$ of

$$
q(a)\,q(Kt(m)K)\,q(b)^{-1}.
$$

`translate` defines these sets by preimages, and `translate_mem` gives the displayed description. They cover the quotient as $m$ varies. Each translate has the measure of the original cell by left and right invariance. Right invariance follows from `GeneralLinear.haar_centralQuotient_isMulRightInvariant` with the quotient topology properties supplied by `glBlockCentralQuotientTopology`. Subadditivity and `radial_volume` yield

$$
\mu(E_m)\le A\left(\prod_i w_i^{m_i}\right)^{-1}
$$

where $A$ is a finite sum of copies of $\mu(q(K))$.

Integral matrices normalize $K$. Thus $\rho(b^{-1})v$ and $\rho^\vee(a^{-1})\ell$ are $K$-fixed. Evaluating a coefficient on the translate removes both factors in $K$ and gives the coefficient at $t(m)$ for these two vectors. `WeakBlock.bound` gives a constant for each pair. Summing these constants yields a uniform bound $C\prod_i s_i^{m_i}$ on the descended norm throughout $E_m$ for any prescribed $s_i>\sqrt{w_i}$. Both finite sums allow overlaps.
