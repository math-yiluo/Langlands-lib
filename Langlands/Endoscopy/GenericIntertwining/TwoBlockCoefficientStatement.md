# The signed two-block local coefficient on GL

`TwoBlockCoefficientStatement` formulates the local coefficient input to the proof of AGIKMS v3, Lemma 2.2.1 (§2.2, p. 39). It restricts to a $p$-adic field $F$, irreducible tempered blocks $\pi_0,\pi_1$ of sizes $k,N-k$ with $0<k<N$, and a unitary additive character $\psi$ with self-dual Haar measure $\nu$.

Let $B=(k,N-k)$ and let $w$ interchange the two blocks. Write $E=wB$ and $\pi'=w\pi$. Choose a nonzero Whittaker functional $\omega$ on the inducing tensor at parameter zero. On the permuted tensor use exactly $\omega'=\omega\circ(\mathrm{tensorReindex}_{\pi,w})^{-1}$. Take families $\Omega,\Omega'$ satisfying `BlockModels.JacquetFamily` for the respective data. These are nonzero Whittaker functionals at every parameter, analytic on flat sections along all complex affine lines. In directions with strictly decreasing real parts they agree with their respective Jacquet integrals on initial open sets containing a real tail. Both cells use the measure built from $\nu$.

For the inversion $(0,1)$ take the Rankin–Selberg $L$-polynomial and $\epsilon$-monomial of $\pi_0\times\pi_1^\vee$, and the $L$-polynomial of $\pi_0^\vee\times\pi_1$ via `IsBlockPairLPolynomial`. With $t=s_0-s_1$, `TwoBlock.gamma` represents
\[
 \gamma(t)=\epsilon(t,\pi_0\times\pi_1^\vee,\psi)
 \frac{L(1-t,\pi_0^\vee\times\pi_1)}{L(t,\pi_0\times\pi_1^\vee)}.
\]
The assertion is that there exists a real $c$ such that whenever $\Re t>c$, every operator $J$ satisfying `IsIntertwiningIntegral` for the signed block representative and $\nu$ satisfies
\[
 \gamma(t)\,\Omega'_{ws}(\mathrm{source}_{E,\pi',ws}(Jf))
   =\Omega_s(\mathrm{source}_{B,\pi,s}(f))
\]
for every induced vector $f$. The two occurrences of `source` identify the respective induced spaces with sections in the Jacquet models. The target already has its tensor factors in permuted order.

This version isolates the unnormalized integral identity in a right half-plane. It leaves the existence of the two Jacquet families and of the intertwining operator separate. Continuation of the identity and evaluation of the normalized operator at zero are further steps.
