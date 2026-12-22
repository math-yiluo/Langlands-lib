# The Whittaker equations for independently given full operators

AGIKMS v3 §1.7, pp. 24–26 defines the Weyl operator and normalization. Theorem 1.8.1, p. 27 compares Whittaker functionals. This module carries out the passage in §2.1, pp. 34–36 from a connected comparison to the two equations on the full smooth orthogonal induction, including the factor $L(\epsilon)$ of Lemma 2.1.4.

`IntegralOn` specifies the full unnormalized operator pointwise by `IntegralAt`. With source and target radicals $M,N$ mapped into the ambient group, representative $a$ and inverted sections $F(g)=f(g^{-1})$, its kernel on $(aMa^{-1}\cap N)\backslash N$ is $F(gn^{-1}a)$. The definition includes absolute convergence. For the ordinary representative $a=i(w)$ use `domainInc` from `ArchimedeanWeylComponents`. For $a=i(w)\epsilon$ use `domainOuter` from the quotient for the connected lift starting at the transported parabolic $S$. In each case the ambient measure is the pushforward of the connected quotient measure.

`IntegralOn.restrict` and `IntegralOn.restrict_outer` pull the ambient integral back along the corresponding measurable equivalence. Induction on a quotient representative identifies the resulting kernel with the connected Weyl kernel. In the second case the last factor $\epsilon$ on the right is absorbed in the source section by `Outer.left`. Hence the connected input is the restriction of $L(\epsilon)F$.

Assume these integral models near the starting parameter on a punctured neighborhood. `ChartRegularity.restrict_smooth` gives restriction at zero for the normalized maps by meromorphic continuation, cancellation in the limit and compact-finite density. This uses the same normalizer on the two groups. Independently `Chamber.line_whittaker` gives the connected equation using `EntireJacquet.line_of_smooth` for the two inducing distributions. Uniqueness of the full continuations reduces their functionals to pullbacks. `JacquetPair.whittaker_of_integrals` and `JacquetPair.exceptional_of_integrals` thus give, for $\nu=p(0)$ and full normalized family $N'$, respectively
$$
 \Psi^w_{w\nu}\circ N'(0)=\Psi_\nu,\qquad
 \Psi^{w\epsilon}_{w\epsilon\nu}\circ N'(0)=\Psi^\epsilon_{\epsilon\nu}\circ L(\epsilon).
$$
The map $N'(0)$ is given independently on the full induction. The comparison assumes the connected `Chamber` and `HilbertTests`, the two `JacquetPair` inputs, unitarity and target admissibility, a preconnected comparison domain containing zero, `ChartRegularity` and continuity of the normalized identity-chart output into the Hilbert space at zero. The proof derives the required restriction at zero without assuming an identification of $N'(0)$ with a lift or convergence of either Weyl integral at zero.
