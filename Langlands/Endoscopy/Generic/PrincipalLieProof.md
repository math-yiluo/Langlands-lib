# Construction of the intermediate distribution

`Langlands.Endoscopy.Generic.principalLie` proves [the Lie algebra criterion](PrincipalLie.md). Apply `Tempered.cosetTransfer` to the two systems of rows. The coset volume and integral hypotheses supply matches for all source tests and give the Fourier identities with factors $\gamma$ and $1$, respectively. Thus the standard relation takes $(x,z)$ to $(\gamma T x,T' z)$ and the nonstandard relation takes $(z,y)$ to $(T'z,T'' y)$. Apply `Tempered.regularRay` at each end. The invariant fibres and regular slices give the two pointwise limits
$$A_n^*(x)\longrightarrow\sum_i\Delta_i D_i(x),\qquad C_n^*(y)\longrightarrow\sum_j D'_j(y).$$

Choose a threshold after which the row identities hold. For each index beyond the threshold use $L_n=a B_r=c B'_s$ on the intermediate test space and take $L_n=0$ for the earlier indices. On each standard pair $(x,z)$ one eventually has $L_n(z)=A_n^*(x)$. On each nonstandard pair $(z,y)$ one eventually has $L_n(z)=C_n^*(y)$.

Choose a nonstandard match $y(z)$ for every $z$. The second equality proves pointwise convergence of the linear forms to $z\mapsto\sum_j D'_j(y(z))$. `linearMapOfTendsto` gives a linear map $\Lambda$ with these values, without requiring the choice of matches to be linear. Uniqueness of limits gives the same formula for every nonstandard match and the weighted formula for every standard match. Applying the nonstandard formula to the Fourier-transformed pair gives $\sum_j D'_j(T'' y)=\Lambda(T'z)$. The existence of a match for every $z$ also forces uniqueness of $\Lambda$.
