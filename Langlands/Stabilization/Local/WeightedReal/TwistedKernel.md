# Twisting an integral kernel on a compact group

`TwistedKernelStatement` is an auxiliary step in comparing traces with
constant terms in the Levi descent of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. I, V.1.2, p. 471.
The twist convention is that of `TwistedInductionStatement` on the
compact subgroup. The kernel transformation is derived by a change of
variables in the compact picture.

Let \(K\) be a second countable compact Hausdorff group with probability
Haar measure \(\mu\), \(E\) a complex Hilbert space, \(\theta\) a topological
group automorphism of \(K\), \(\omega\) a continuous unitary character of
\(K\), and \(U\) a unitary operator on \(E\). Write \(i\) for the inclusion of a
closed complex subspace \(S\) of \(L^2(K,E)\) and \(p\) for the orthogonal
projection onto it. Suppose \(I,\tau\) are bounded linear operators on
\(S\), with \(\tau\) surjective. For a dense set of \(v\in S\), suppose
\[
  (i\tau v)(\theta k)=\omega(k)^{-1}U((iv)(k))
  \quad\text{for almost every } k.
\]
Assume that a continuous operator-valued kernel \(A\) on \(K\times K\)
represents \(iIp\), using integration in its second variable.

Then the continuous kernel
\[
  B(k,l)=\omega(l)^{-1}A(k,\theta l)\circ U
\]
represents \(iI\tau p\) on the entire ambient Hilbert space. Its
operator-valued diagonal integral is
\[
  \int_K B(k,k)\,d\mu(k)=
  \int_K \omega(k) A(k^{-1},\theta(k^{-1}))\circ U\,d\mu(k).
\]
This formula uses inversion invariance of compact probability Haar
measure. The hypotheses leave the construction of \(A\) and \(\tau\)
to the particular representation. No trace-class assertion is required.
