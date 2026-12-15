# Approximating the cyclic transfer discrepancy by regular tests

Fix the cyclic extension, character, basis, sign eigenvector and Haar
measures of `CyclicInductionTransferApproximation`. Write $H=\mathrm{GL}_m(E)$,
$G=\mathrm{GL}_{md}(F)$ and $R$ for restriction of scalars. Assume that some
$\delta\in H$ has regular semisimple image. Given Schwartz–Bruhat tests
$\varphi$ on $G$ and $f$ on $H$, the result gives increasing clopen sets
$U_j$ exhausting the regular-image locus, and regularly supported tests $g_j$
on $H$. For compatible measures the orbital integral of $g_j$ at $x$ is zero
off $U_j$. On $U_j$ it is
$$
 \Delta(x)\Lambda^G_\kappa(\varphi,Rx)-\Lambda^H(f,x)
$$
with the same measure on the common centralizer. For any irreducible lift
$\pi$ of an irreducible $\tau$ with intertwiner $A$ and lift constant $c$,
$c\operatorname{tr}\tau(g_j)$ tends to the twisted trace of $\varphi$ minus
$c\operatorname{tr}\tau(f)$.

The proof `cyclicInductionTransferApproximation` pulls the clopen exhaustion
of `cyclicInductionRegularExhaustion` back along $R$. Use
`cyclicInductionRegularTransfer` to transfer each cutoff of $\varphi$ and
subtract the corresponding cutoff of $f$. On regular images the two cutoff
factors are constant along the respective orbits by conjugation invariance.
The orbital integral of the difference splits by integrability on regular
semisimple orbits. Outside the regular-image locus both tests vanish on the
whole orbit. The trace limit follows by subtracting the ordinary cutoff
trace limit from the twisted one in `CyclicInductionRegularExhaustion` with
the indicated lift normalization.
