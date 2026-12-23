# Inverting the prime coefficients on all faces

`PrimeFaceExpansionStatement` is the simultaneous form of (17.9)
in J. Arthur, *An introduction to the trace formula*, §17, pp. 97–98
in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*
(Clay Mathematics Proceedings 4, 2005). It uses the restriction to the
Levi of each face described on p. 97. These are the prime coefficients
occurring in the comparison in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5(2).

Let \(d\) be a smooth family for the root set \(R\) and the Levi flat
\(a\). There is a finite set \(Z\) of nonzero vectors in \(a\) such
that, whenever the real spectral parameter \(\Lambda\) is nonzero on
every member of \(Z\), the following holds for every face \(Q\).
Put \(b=\operatorname{faceSpace}(Q)\) and let \(\mu\) be the restriction
of \(\Lambda\) to \(b\). Then

\[
 d_Q(i\mu)=
 \sum_{K\subseteq Q}
 \theta_Q(i\mu)\,
 \theta_{Q\cap M_K}(i\mu)^{-1}\,d'_K(i\Lambda_K).
\]

Here the indices are positive root sets, so \(K\subseteq Q\)
corresponds to containment of parabolic groups in the reverse order.
`famRestrict` implements the left side, and `dPrime R a d K Λ`
already incorporates restriction of the parameter. The two displayed
theta factors are formed in \(b\). The nonvanishing assertions cover
the denominators in the displayed sum and in the defining formula for
each prime term, including the hatted theta factors. The identity is
stated on this common regular set.
