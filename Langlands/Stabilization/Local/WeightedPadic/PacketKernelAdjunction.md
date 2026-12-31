# Reversing the tests in a truncated ordinary packet kernel

`KernelSpectrum.PacketKernelAdjunction` is a change of variables for the
ordinary summands in `PacketAsymptotics`. It addresses the order of the
tests in Waldspurger, *La formule des traces locale tordue*, §§3.1–3.2,
pp. 48–49 (arXiv:1205.1100v2). There the kernel conjugates the first
test and the Fourier expansion is in the second. Here the ordinary packet
projection \(P\) is initially applied to the first test \(h\).

Write \(G\) for the rational points of the source, \(\alpha\) for its twist
and \(S\) for any subgroup of the fixed centre with compatible orbit
measure \(m\). Let \(e:S\backslash G\to G/S\) send \(Sx\) to \(x^{-1}S\).
For an admissible character and tests \(h,f\), let \(K\) be the inner
integral of `packetKernel` pulled back to \(S\backslash G\). The statement
asserts integrability in the group variable at every fixed-centre coset
and the existence of a continuous \(H\) on \(G/S\) satisfying
\[
 H(xS)=\int_G\overline{f(y)}\,\omega(x)
            (P h)(x^{-1}y\alpha(x))\,dy,\qquad
 K(q)=\overline{H(e(q))}.
\]
For every cutoff \(\kappa\), the corresponding identity of integrals is
\[
 \int_{S\backslash G}\kappa(q)K(q)\,d\nu(q)
   =\overline{\int_{G/S}\overline{\kappa(e^{-1}(t))}\,H(t)\,d(e_*\nu)(t)},
\]
where \(\nu=m.\nu\). The equality uses Lean's total Bochner integral.
The statement also gives integrability on the left for continuous,
compactly supported cutoffs.

This internal formulation comes from the substitution
\(y\mapsto x^{-1}y\alpha(x)\), two-sided Haar invariance and unitarity of
\(\omega\). Transporting the quotient measure by \(e\) keeps track of
the normalization. No asymptotic estimate is part of the identity.
