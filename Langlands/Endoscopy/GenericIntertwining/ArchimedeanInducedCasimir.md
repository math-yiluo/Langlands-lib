# Casimir operators on smooth induction

Let $\sigma$ be a unitary Hilbert representation of the zero Levi of $P$.
On all smooth sections of normalized induction at a complex parameter $x$,
`indLie` gives the infinitesimal translation $D_x$ as a real linear map into
complex endomorphisms. Its value on each Lie algebra element is `indDerivative`.
The proof transports the real linearity and bracket identity for derivatives of
smooth vectors through `smoothInductionToHilbert`, using injectivity of the
smooth Hilbert realization.

`indCasimir` is $C_G(D_x)$ for the regular trace form, and `indCentral` is
$$
 A_x=C_G(D_x)-\chi_P(x)\operatorname{id}
$$
where $\chi_P$ is `splitCasimirScalar`. For any parabolic pair $Q$ of the same
group, `indLeviCasimir` is $B_{x,Q}=C_{M_Q}(D_x|_{\mathfrak m_Q})$ on these
same sections. `indCasimir_decomposition` specializes
`traceCasimirOperator_decomposition` to give $C_G(D_x)$ as the sum of
$B_{x,Q}$, the ordered split expression for $Q$, and the doubled nilradical
term for $Q$. The real coefficients in the split correction are cast to
complex scalars.

Both $C_G(D_x)$ and $A_x$ commute with translation by every group element.
This follows by moving the translation through each of two derivatives and
using adjoint invariance of the trace contraction. The Lie bracket identity
and infinitesimal invariance give commutation of $A_x$ with each $D_x(X)$,
hence also with $B_{x,Q}$ by its finite sum formula.
