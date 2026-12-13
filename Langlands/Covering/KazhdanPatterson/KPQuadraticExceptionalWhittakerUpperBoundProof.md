# Whittaker multiplicity at most one for the dyadic double cover of GL₂

`Langlands.KazhdanPatterson.kpQuadraticExceptionalWhittakerUpperBound` proves `Langlands.KazhdanPatterson.KPQuadraticExceptionalWhittakerUpperBoundStatement` in every field universe. This is the upper bound in Kazhdan–Patterson, *Metaplectic forms*, Corollary II.2.6(b), printed p. 127, in the case of the double cover of $\mathrm{GL}_2$ over a dyadic local field of characteristic zero. The proof is local. It works for both Hilbert symbol conventions and each nontrivial unitary additive character. The local calculation makes no use of a restriction on $|2|$.

## Proof

The long Weyl element is the unique simple reflection. `kpQuadraticExceptionalWhittakerUpperBoundAtCover_of_transpose` uses convergence and comparison of intertwiner images to reduce the given measure to the coordinate measure. The Whittaker dimension is then computed by the rank of the transpose on the dual inducing spaces.

The main step is the factorization `Quadratic.transpose_factor`. Write $\gamma_t$ for the torus factor of the simple Gauss decomposition, $\rho$ for the inducing action, and $a_q$ for representatives of the square classes. The substitution $t^{-1}=a_qy^2$ in the cutoff integral turns its oscillating factor into $\psi(a_qy^2)$. The exceptional character cancels the density in the change of variables. Stable Gaussian integration then shows that the image of each evaluation factors through
\[
 M=\sum_q G(a_q)\rho(\gamma_{a_q^{-1}}),\qquad
 G(ab)=G(a)G(b)\varepsilon(H(a,b)),\qquad G(ay^2)=G(a)/|y|.
\]
All measure constants can be absorbed into the linear form applied after $M$.

`kpQuadraticGauss_finrank_le_one` proves the rank estimate for this sum. After removing $\rho(\gamma_1)$ the weighted operators form an action of the square-class group. The Hilbert factor in the Gaussian product law cancels the factor from multiplying the coroot lifts. Averaging this action gives rank at most one by Hilbert duality and irreducibility of the inducing representation.

Finally `finrank_range_le_of_torusEvaluation_factor` uses the spanning family of evaluations to bound the rank of the transpose by the rank of $M$. The reduction to the transpose converts this to the stated cardinal rank bound.
