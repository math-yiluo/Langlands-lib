# Support of the sum over local Levis

Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 22–26, reduces the splitting sums to one distinguished place. Here is a direct argument starting with the expansion indexed by **all** families $(L_v)_{v\in V}$ of local Levis between $M_v$ and $G_v$. It applies to the invariant difference and to the principal stable expression at an unstable place.

## The coefficient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.1.3–4, pp. 595–597, use Haar measures on the real spaces. The coefficient $d$ is zero unless
$$
\mathfrak a_{M_V}^{G}=
\Delta_V(\mathfrak a_M^G)\oplus\mathfrak a_{L_V}^{G}.
$$
In the direct sum case it is the volume ratio in VI.1.4. The local and global measures can be independent. VI.4.2, p. 678, replaces $d$ by $e=d/k$ on its support, with $k$ the order of the kernel of the indicated map of dual centres. `supported_mul` applies in particular to multiplication by $1/k$.

`LeviFamily` uses the relative spaces for a group scheme inclusion $m$ from `RelativePlaces`. The local variables index the Levi labels. `base` represents $M_v$, `full` represents $G_v$, and `space` represents $\mathfrak a_{L_v}^{G_v}$ in $\mathfrak a_{M_v}^{G_v}$. The ambient subspace is zero, and only the base label can give the entire space. The diagonal sections are required to be left inverted by the actual projections `projectRelative` on the duals of rational characters.

`Covers` is the spanning consequence of the direct sum after projection to the local relative spaces. `covers_of_span` proves this implication for surjective quotient maps which send the diagonal and the Levi subspaces into their indicated positions. `Supported` only asks for this spanning condition when the coefficient is nonzero.

Suppose $L_v=G_v$. For arbitrary local coordinates $x$, the diagonal parameter $z$ in a decomposition must satisfy $x_v=\Delta_v z$, so $z$ is the projection of $x_v$. Varying $x_v$ shows that the projection is bijective (`full_bijective`). Setting $x_v=0$ forces $z=0$, so every other subspace must be the whole relative space. This proves `eq_single`. In particular a finite place where the projection has nonzero kernel has zero coefficient in the resulting single-place sum.

## Splitting

`expansion` forms $\sum_L c(L)\prod_v I_v(L_v)$, with the local constant terms and the given distribution arguments understood in $I_v$. For the ordinary splitting see VI.1.11 (1), p. 606, for the endoscopic splitting VI.4.5 (3) and Proposition (i), pp. 686–687, and for the principal stable splitting VI.4.2 Proposition (i), pp. 678–679. These formulas have different domains. In particular VI.4.5 (3) defines the ordinary-indexed endoscopic expression on the geometric space with the archimedean equisingularity restriction of VI.1.8, p. 602. Proposition (i) there concerns an elliptic relevant endoscopic datum and the stable space $D^\mathrm{st}_\diamond$. At finite places VI.1.8 identifies the orbital, transferred orbital and geometric spaces. The calculation here starts with the indicated sums and does not extend any of these analytic domains.

`extract` discards families with no ambient entry if their summands vanish, then reindexes by the unique ambient place. In `difference` the two families of values agree on every proper Levi by the lower comparison. In `stable` the proper entries vanish at the unstable place. The surviving products have the weighted factor at $v$ multiplied by $c(G_v,M^v)$ and ordinary base factors elsewhere. Keeping the coefficient in `factors` avoids any equality of local and global measure choices. `omitted` removes terms outside the distinguished finite places, using the archimedean comparison or a vanishing complementary factor at infinity.
