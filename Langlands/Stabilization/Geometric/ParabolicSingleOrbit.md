# Induction carried by one ambient conjugacy class

The ordinary orbital integrals and the induction pairing of Arthur,
*A stable trace formula. I. General expansions*, §1, pp. 16–19 and
22–23, motivate this measure comparison. `ParabolicSingleOrbitStatement`
is derived from `ConjugacyMeasureStatement` and
`ParabolicConjugacyMeasureStatement`.

Work with second countable locally compact Hausdorff groups $G,L$
and their Borel measurable spaces. Take `ParabolicFactors` on $G$,
so $G=PK$, $K$ is compact, and $P=MU$ is closed with a continuous
Levi projection in the semidirect decomposition. The groups $G,M,U$
are unimodular. Fix the indicated Haar measures on $G,U,K$, including
right invariance on $G$. Write $\delta$ for the modulus of the action
of $M$ on $U$. The normalized average is
$$
  C f(a)=\delta(a)^{1/2}
     \int_U\int_K f(k^{-1}auk)\,dk\,du,\qquad a\in M.
$$

Let $e:L\to M$ be a closed embedding of groups such that each inner
conjugation of $M$ acts on $e(L)$ by the image of an inner conjugation
of $L$. Fix representatives $x\in L$ and $y\in G$ with right invariant
centralizer quotient measures $m,n$. Assume the orbital image of $m$
is finite on compact sets. Suppose $e(x)u$ is conjugate to $y$ for
almost every $u$ in the radical with respect to $du$.

Push the orbital image of $m$ to $M$ by $e$, take its product with
$du$ and $dk$, and push forward by $(a,u,k)\mapsto k^{-1}auk$ to
obtain $\rho$. This measure is finite on compact sets and invariant
under conjugation. There exists a positive real scalar $c$ such that
$\rho=c\,n_{\mathrm{orb}}$, where $n_{\mathrm{orb}}$ is the orbital
image of $n$. If the orbital integral of $f:G\to\mathbb C$ against
$n$ converges absolutely, then $f$ is integrable for $\rho$ and the
orbital integral on the left below converges absolutely, with
$$
  m.\mathrm{eval}(C f\circ e)
    =\delta(e(x))^{1/2}\,c\,n.\mathrm{eval}(f).
$$
The radical orbit hypothesis is an input. The scalar depends on the
measures and is independent of $f$. The modulus is retained because
the representatives need not be unipotent.
