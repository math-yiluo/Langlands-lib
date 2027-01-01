# The compact coordinate action of a real unitary Levi parameter

Suppose `IsUnitaryParameter N σ ψ` and $N>0$. For $|z|=1$, `unitary_compact_scalar` proves
\[
 \sigma(z^2 I_N)v = \det\big(\psi(z)_{\mathrm{GL}_N}\big)\,v.
\]
Here $z$ is included in the real Weil group from the complex Weil group and the determinant uses the matrix component. This is an internal comparison for the unitary rank-one reduction of the same-Levi integral in AGIKMS, arXiv:2410.13504v3, Appendix A.6, p. 151.

Write $z=\exp(i\theta)$ using its argument. `unitaryCentralAxis N θ` is the scalar matrix $2i\theta I_N$. The entry criterion `unitaryLie.mem` places it in the real unitary Lie algebra. It is skew-Hermitian, commutes with every matrix and exponentiates to $z^2 I_N$ by the exponential formula for diagonal matrices.

Take the presentation and the matching block data $D$ from `IsUnitaryParameter`. By `presentation_central` the action is $\exp(\lambda(Y))$ on every vector, where $Y$ is the lift of this direction to the constituent Cartan. Each standard basis vector supplied by `UData.Matches` is a nonzero eigenvector. Comparing its compact weight with scalar multiplication gives $i e_j(Y)=2i\theta$ on the paired blocks and $i t_l(Y)=2i\theta$ on the residual coordinates. The coefficients in the formula for $\lambda$ are $k_j$ and $m_l/2$, respectively. Thus
\[
 \lambda(Y)=i\theta\left(2\sum_j k_j+\sum_l m_l\right).
\]
Exponentiating and applying `unitary_angular_det` gives the displayed action.

When `Fin N` is a subsingleton, `unitaryLineAction` supplies `UnitaryLineAction`. The test provides an index, so $N>0$ and the determinant equals the sole diagonal entry. In dimension zero the test is vacuous.

Finally, `coordinateAction_of_unitary` treats a standard flag of a real quasi-split unitary group with injective level, a frame reading the underlying matrices, and `RealLevi.IsUnitaryLeviParameter b c π Φ`. It gives `CoordinateAction` on the restriction of $\pi$ to the zero Levi. Indeed, the Levi parameter provides the Hilbert block model, irreducibility and character parameters for the general linear factors, and a parameter for the middle factor. Apply `coordinateAction_of_lines` with `glLineAction` and `unitaryLineAction` to obtain the compact representatives and their action by the diagonal entries of $\Phi(z)$ for all $i\le i^{\mathrm{rev}}$.
