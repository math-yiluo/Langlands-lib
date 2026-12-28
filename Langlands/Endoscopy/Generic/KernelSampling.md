# Finitely many samples distinguish the orbital Fourier kernels

`KernelSamplingStatement` is a finite-dimensional consequence of the
orbital integral formula for the Fourier transform. It serves to recover
individual coefficients in the ordinary kernel comparison for AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, Appendix D.3.

Let \(F\) be a nonarchimedean local field of characteristic zero. Let
\(P\) satisfy `Kernel.IsKernel` for an affine group scheme \(G\) locally of
finite type over \(F\) and a unitary additive character. Take a finite
transversal \((x_i)\) for the rational orbits in a set of regular rational
Lie algebra elements. There is a finite set \(S\) of regular rational Lie
algebra elements such that for complex coefficient families \(b,c\),
\[
  \sum_i b_i\widehat i(x_i,z)=\sum_i c_i\widehat i(x_i,z)
  \quad (z\in S)
  \quad\Longrightarrow\quad b=c.
\]
Here \(\widehat i\) denotes `P.iHat`. The sampling set may depend on the
kernel and the chosen transversal.
