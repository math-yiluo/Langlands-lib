# Centralizers under elliptic torus factorization

`RealTorusCentralizerStatement` is a coordinate version of the centralizer comparison in Kaletha–Mezo, §5.2, Lemma 5.2.3, p. 35 (`kaletha-mezo-2605-06922-v1-pdf`). It is derived for the stable even orthogonal setting in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`). The groups here are the ordinary dual groups with the outer involution. The statement makes no comparison with a central cover used for rigid inner forms.

Take a real Weil section $\phi$ in dimension $2(m+1)$ with pairwise inequivalent irreducible orthogonal constituents, including the two real lines as in `HasRealLines`. Suppose an injective outer-equivariant lift $f$ satisfying `IsEllipticLift` and a special isometry $g$ give
$$
g\phi(w)=f(\phi_T(w))g
$$
in the L-group for the shifted torus section $\phi_T$ of a tuple $k$. The statement asserts that the natural homomorphism from the disconnected torus centralizer to the full orthogonal centralizer is an isomorphism. More precisely there is a group isomorphism
$$
E:\{\pm1\}^{m+1}\times\{\pm1\}\longrightarrow
\operatorname{Cent}(\phi^{\mathrm{std}},\mathrm O_{2(m+1)}(\mathbb C))
$$
with $g E(s,a) g^{-1}$ equal to the image of the pair signs $s$ under the dual torus map followed by the component representative of $a$. The component projection of $E(s,a)$ is $a$. The formula specifies the map for the given factorization. In particular the final sign factor in the product records the outer component, independently of the sign on the last pair. The hypotheses concern the original constituents and the factorization, with no additional ordering requirement on $k$.

## Results proved in the module

`elliptic_centralizes_iff` computes the dual torus centralizer for arbitrary nonnegative exponents. Multiplying in the semidirect product and cancelling the torus part reduces commutation to being fixed by every Weil element. At $j$ this says $t^{-1}=t$, and it suffices because the action factors through inversion. `ellipticSigns_range` identifies this condition with a unique tuple of signs by solving $t_i^2=1$. The last-coordinate inversion fixes every such tuple. It also fixes the shifted section because its last character is trivial. Thus the outer component acts trivially on the torus centralizer and the disconnected centralizer is a direct product.

`IsEllipticLift.dualMap` restricts the lift to the torus over the identity. For an injective lift the restriction is injective, and `IsEllipticLift.centralizes_iff` pulls the commutation equation back through the lift to the original torus. Equivariance gives `sign_fixed`, so the two factors multiply to a homomorphism `signExtension` into the dual semidirect product. The two coordinates give injectivity. `signExtension_mem` proves centralization of the factored section in the orthogonal realization. It uses the special centralizer comparison in `orthogonalSection` and outer invariance of the factored section.

The comparison statement additionally requires exhaustion of the full centralizer after transport by $g$ and compatibility with the component map. `RealTorusCentralizerStatement.of_stable` combines it conditionally with the block, discriminant, torus form and lift statements for an actual stable real L-parameter with finite dual centralizer. It obtains the lift from the determinant sign, uses the two real lines to choose the ordered weights and applies `IsEllipticLift.factor` to supply $g$.
