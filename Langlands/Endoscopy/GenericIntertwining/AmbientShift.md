# Ambient characters and the same-Levi integral

Let $P,Q$ have common Levi $M$. Suppose a smooth character $\chi$ of $G$ is trivial on $K$, $N_P$ and $N_Q$, and that $\sigma(m)v=\chi(m)\pi(m)v$. These are the data of `LeviParabolic.AmbientShift`. This is an internal change of parameter for the normalized induction in AGIKMS §1.7 and the maximal steps of §§2.1–2.3. It does not assert that every change of parameter has such an extension.

For $R=P,Q$, the induction equivalence sends $f(g)$ to $\chi(g)f(g)$. Indeed $m_R(p)^{-1}p$ belongs to $N_R$, so the inducing actions agree after twisting, with the same half modulus. The equivalence leaves the restriction to $K$ unchanged. `transport` twists an intertwiner and conjugates it by these two equivalences.

`integral` preserves `IntegralAtOne` for the very same quotient measure. Write the input as the image of a section for $\pi$. On representatives in $N_Q$ the integrand is unchanged, and the output at $1$ is unchanged as well. Each smooth dual test for $\sigma$ pulls back to the same linear form in the smooth dual for $\pi$ by the contragredient equivalence for the restricted smooth character. Thus the same descended function witnesses the weak integral.

If $M$ is closed and $\sigma$ is smooth, `eq_transport` identifies any second realization of the integral with the transported operator. Equivariance gives the integral at every group element. Equality on representatives identifies its two descended functions, and uniqueness of smooth weak integrals on $M$ gives the result. There is no change of variables or renormalization of measure.
