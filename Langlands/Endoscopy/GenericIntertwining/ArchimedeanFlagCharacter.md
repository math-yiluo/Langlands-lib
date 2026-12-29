# The full Levi character of a complete flag

This is a derived criterion for the stabilizer hypothesis in the ordinary and twisted comparisons of AGIKMS v3, Theorem 1.8.1. The matrix flag has distinct labels. The zero Levi acts irreducibly and unitarily on the inducing Hilbert space. The character on the full Levi includes the action of the split part.

`flagCharacter` is the continuous multiplicative map $\lambda$ to $\mathbb C$ determined by $\pi(m)x=\lambda(m)x$. The scalar action follows from `FlagPair.scalar`, which uses commutativity of the full Levi and Schur's lemma on the zero Levi. For a fixed nonzero vector $v$, the scalar is the continuous matrix coefficient $\langle v,\pi(m)v\rangle/\langle v,v\rangle$. Cancellation on $v$ gives the identity and product laws, as well as uniqueness. The values on the zero Levi have norm one by unitarity.

Given `SplitAction` with parameter $t$, `flagCharacter_factor` gives

$$
\lambda(m)=\lambda(m_0)\exp(t(H(m)))
$$

from the product of `zeroLeviPart` and the exponential of `splitCoord`. This gives norm one on the full Levi for an imaginary parameter. When the adjoint is the standard star, `flagCharacter_diagonal` takes $H(m)$ to be the diagonal of logarithms of the norms of the diagonal entries, using `splitCoord_diagonal`.

For any continuous Levi endomorphism $f$, `equivalent_iff_flagCharacter` identifies equivalence of the pullback with $\lambda(f(m))=\lambda(m)$ for all $m$. An equivalence forces equality of the scalar actions, and in the reverse direction the identity intertwines. When the pullback has split parameter $s$, `equivalent_iff_zero_and_split` reduces this to $s=t$ and the character test on the zero Levi. The forward implication uses `SplitAction.unique`, and the reverse implication uses the split decomposition of the action. One can use `leviConjugation` or `twistedLevi` for $f$ when the respective maps have the indicated domain and codomain. No claim of automatic invariance is made.
