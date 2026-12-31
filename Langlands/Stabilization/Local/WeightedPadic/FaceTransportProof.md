# Wall transport for the weight at a face

`faceTransport` proves `FaceTransportStatement` for every face at once.
Write $c$ and $c'$ for the two operator-valued chamber germs. Let $Q$ be a
face, let $\alpha$ be the crossed root and let $v$ be its projection to the
Levi flat. Put $t=\ell(v)$ and $k=U(t/2)$.

## Restriction of the two sums

The wall and half-shift computation follows `ChangeParabolicReductionProof`.
For a chamber $S$ it gives

$$
c'_S(\ell)A(\ell)k x =
A(0)c_S(\ell)
\begin{cases}
 U(t)x & \alpha\in S,\\
 k^2 x & \alpha\notin S.
\end{cases}
$$

In fact the forward comparison at $\ell$ and the product comparison at
$\ell/2$ give these two cases after commuting the forward ratio and $k$.
The endomorphism $E(t)=t^{-1}(U(t)-k^2)$ tends to zero. Both terms in the
difference have value $1$ and derivative $U'(0)$ at zero. At $t=0$ the
quotient is defined to be zero.

Use $p_S(\ell)=t c_S(\ell)$ for $\alpha\in S$ and zero otherwise.
This is a smooth family germ. If the sign of the root changes between
adjacent chambers, the displacement on the common wall kills $v$.
`restrict_germ` shows that restricting any smooth operator germ to the
chambers $Q\cup P$ over $Q$ preserves the wall conditions, using
`isAdjacentAlong_face_union`. Apply this both to $c$ and to $p$, so the
argument also includes faces on which the sign of $\alpha$ is fixed.

For the sum $\Sigma_Q$ with the theta denominators of the Levi arrangement,
the chamber identity therefore gives

$$
 (\Sigma_Q c')(\ell) A(\ell) k x =
 A(0)\big((\Sigma_Q c)(\ell) k^2 x + (\Sigma_Q p)(\ell) E(t)x\big).
$$

## Limit and trace

`banachWeight` gives norm limits for all three sums through regular
displacements of the Levi arrangement. The error term tends to zero,
and the two limiting operators satisfy $W'A(0)=A(0)W$. The same limit
theorem applied to the continuous linear functional of taking trace against
the test operator identifies each traced limit with `faceWeight`.
Finally the assumed intertwining of test operators and invertibility of
$A(0)$ give equality of these traces by conjugation.
