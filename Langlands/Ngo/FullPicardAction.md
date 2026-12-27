# From the neutral to the full local Picard action

`Langlands.Ngo.FullPicardActionStatement` isolates the action needed to compare the two groupoids in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.7, p. 147. It is an internal statement about groups of points and cosets.

Let $F$ be a nonarchimedean local field, $J$ a commutative group scheme over $F$, and $D$ a model of $J$ with relative identity component. For any valued field extension $L/F$, put

$$P^0 = J(L)/D^{\mathrm{neutral}}(\mathcal O_L),\qquad
P = J(L)/D^{\mathrm{full}}(\mathcal O_L),$$

using the images of the integral sections. There exists a surjective homomorphism $\pi:P^0\to P$ induced by the identity on representatives, with finite kernel. It intertwines the operators induced by every $F$-automorphism $\rho$ of $L$ preserving the valuation ring in both directions.

Take a reductive Lie orbit with centralizer $J$ and assume `IntegralConjugation` for the full model over $L$. Thus full integral centralizer points fix each coset satisfying the integral Lie test. Given any `CosetFibre` for the neutral model and $\rho$, its action on those same cosets factors through $\pi$. The resulting full action is given by centralizer multiplication on representatives and is compatible with the original permutation of cosets induced by $\rho$.

Only the action and the coefficient operator are compared. The statement neither identifies the kernel with a geometric component group nor supplies coordinates on the full coinvariants. The comparison of weighted masses requires further arguments.
