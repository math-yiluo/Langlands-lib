# Cartan identities on cochain pairings

The internal type `CochainFamily` collects alternating cochains in all nonnegative degrees. Insertion $i_X$ lowers degree, $d$ raises degree with zero output in degree zero, $s$ multiplies degree $q$ by $(-1)^q$, and the Lie derivative acts degree by degree. The contraction formulas in `ChevalleyEilenbergSquare` give Cartan's identity and the commutator of the Lie derivative with insertion. Both insertion and the differential anticommute with $s$.

For a conjugate-linear map $\sigma$ on the Lie algebra and a sesquilinear functional $P$ linear in the first slot, `insertPair` is
$$I_XP(f,g)=P(i_X f,g)+P(sf,i_{\sigma X}g).$$
Define $\partial$ by using $d$ in place of both insertions, and $A_X$ by applying the Lie derivatives for $X$ and $\sigma X$ to the two slots and summing without a parity sign. These operations are defined by precomposition. Expansion in the two slots gives
$$I_X^2=0,\qquad \partial I_X=A_X-I_X\partial,\qquad A_X I_Y=I_Y A_X-I_{[X,Y]},$$
where the last identity requires $\sigma$ to preserve brackets. The parity relations cancel the cross terms in the first two formulas. Polarizing the square-zero formula proves anticommutation of the insertions. These identities permit the construction of exterior pairings by iterated insertions.
