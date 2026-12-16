# Singular roots of the even chamber vector

`evenVector` is the trace dual of `evenSum`. Trace invariance and uniqueness of the dual show that an element of the compact Weyl normalizer fixing the sum fixes the vector. For a normalized restricted root triple $D$ at $\alpha$, the commutator formula gives
\[
 B(H_\alpha,X)=\alpha(X)c_D,\qquad c_D=B(E_\alpha,E_\alpha^\dagger)>0.
\]
Here $B$ is the ambient trace form. Positivity follows by setting $X=H_\alpha$. If $2\alpha$ is a root with normalized triple, the difference $H_\alpha-2H_{2\alpha}$ is annihilated by both roots and hence has zero length. This proves equality of the coroots with the indicated scaling, so the sign at $\alpha$ is the square of the sign at $2\alpha$ and equals the identity.

For a fine compact label, `evenVector_pos` transfers the positivity of `evenSum` on the corresponding coroots to strict positivity of every positive even root on `evenVector`. Call a root singular if it vanishes on this vector. Such a root cannot be even, by applying positivity to it or its negative. If it had a half root, that half root would be reduced and its sign would be trivial by the doubling argument. Thus every singular root is reduced and its sign evaluates under the inducing character to $-1$.

The parity argument for the singular roots in Vogan (1981), §4.3, is implemented in `singular_cartan_even`. Reflecting a singular $\beta$ in a singular $\alpha$ gives a third singular root. The transported coroot is $H_\beta-\alpha(H_\beta)H_\alpha$. Integrality and `sign_add_zsmul` express its sign as the product with this same integer exponent. Since all three sign values are $-1$, the exponent must be even. This argument applies without assuming that this reflection stabilizes the character.
