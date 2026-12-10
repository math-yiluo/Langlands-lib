# Operator-norm holomorphy of split approximate identities

For a finite central cover and a minimal parabolic pair, let \(K\) be
the lifted maximal compact and let \(H\) and \(k_K\) denote the split
logarithm and compact coordinates of the lifted Iwasawa decomposition.
For a fixed group element \(g\), `coverMinimalParameterLogCLM` maps
\(\nu\) to \(k\mapsto-\nu(H(g^{-1}k))\) in \(C(K,\mathbb C)\). The
map is continuous linear because the complex parameter space is
finite-dimensional. In `differentiable_coverMinimalCompactAction`, the
Banach algebra exponential gives the split weight after shifting the
parameter by \(\rho\). Pointwise multiplication against the fixed
function \(k\mapsto v(k_K(g^{-1}k))\) is bounded linear in the weight.
This proves that \(\nu\mapsto A_\nu(g)v\) is entire in the supremum norm.

For a Haar measure \(\kappa\) on \(K\) invariant under inversion,
`differentiableOn_coverSplitApproximateIdentity` takes an induced seed
family of fixed compact restriction \(v\), a continuous compact seed
\(b\), a determinant power \(N\), and a split time \(s\). The theorem
assumes complex differentiability of the scalar normalization
\(c_{\nu,N,s}\) on the parameter set and proves complex differentiability
there in the operator norm on continuous compact sections. The operator
at \(\nu\) sends an input \(u\) to
\[
  c_{\nu,N,s}\int_K \langle b(1),u(r)\rangle\,
       (A_\nu(a_s)v)(r^{-1}k)\,d\kappa(r)
\]
at \(k\in K\), where \(a_s\) is the lifted split element. The formula
follows from the compact integral of induced translates and the
fixed-restriction identity for the minimal compact action.
`compactLeftConvolutionCLM` gives bounded bilinearity in the coefficient
of \(u\) and the translated section. Thus the dependence on the
translated section is continuous linear with values in the operator
space, and multiplying by \(c_{\nu,N,s}\) gives the result.

The split translates and compact matrix coefficients arise in
Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §§12.1.4–12.1.5, in the approximate identity and the proof of
Theorem 12.8.
