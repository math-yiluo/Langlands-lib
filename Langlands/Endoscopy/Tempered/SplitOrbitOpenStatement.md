# Separating a regular nilpotent in the split symplectic and odd orthogonal Lie algebras

The regular nilpotent comparison in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3) singles out a rational orbit. This is a local geometric result for separating the nilpotent terms before Fourier transform in the two split matrix families. It uses the matrix topology over a characteristic-zero nonarchimedean local field.

`SplitOrbitOpenStatement` takes an infinitesimal isometry $Y$ whose matrix powers vanish exactly from the matrix size onward. This condition holds for the negative simple sums of `SplitCentralizerStatement` with every coefficient nonzero. There is a function $a$ on the Lie algebra taking $Y$ to the identity, continuous at $Y$, such that all sufficiently close nilpotent $X$ satisfy $X=a(X)Ya(X)^{-1}$. The conjugator lies in the rational form group, including the determinant condition in odd orthogonal type.

Consequently $Y$ lies outside the topological support of every distribution represented by an orbital integral at a nilpotent $Z$ in another rational orbit. This uses the given measure on the stabilizer quotient and the orbital integral formula on all Schwartz–Bruhat functions. No existence or normalization of these distributions, or assertion about their Fourier supports, is included.
