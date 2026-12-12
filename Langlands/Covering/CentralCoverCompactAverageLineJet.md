# Compact averages and line jets

Let \(B\) be a compact subgroup of a topological group, with a Borel probability measure \(m\) and a continuous complex weight \(a\). For a function \(f\) on the group put
\[
  A f(g)=\int_B a(b) f(gb)\,dm(b).
\]
`CompactAverageLineJetStatement` assumes a family \(G_z\) holomorphic in \(z\) on an open set in \(\mathbb C^r\) at each group element. Assume each line jet is continuous in the group variable. Also assume that for each fixed \(g\) and each parameter \(x\) in the open set, \(G_z(gb)\) stays bounded for all \(b\in B\) and all \(z\) in some neighborhood of \(x\). Then \(A G_z\) is pointwise holomorphic there, and its line jets of every order are the averages of the corresponding line jets of \(G\).

The proof `compactAverageLineJet` uses the zeroth jet for continuity and bounds the weighted integrand by the supremum norm of the weight times the local bound. On a sufficiently small open neighborhood, `differentiableOn_integral_of_bounded` gives holomorphy of \(J(z)=A G_z(g)\). Restrict to a small closed disk on the line \(z=x+t e\). There both the integrand and \(J\) are bounded, so their difference admits a constant integrable majorant. The integral of the difference vanishes since \(m\) has mass one. By `integral_iteratedDeriv_mul_eq_zero` with multiplier one, the same holds for its derivative of any order at zero. Analyticity on the line allows the derivative to distribute over the difference. Continuity of the given jet gives integrability on \(B\), so splitting the resulting integral proves the identity.
