# Integrated action for a lifted minimal pair

Let \(b\) be a continuous compactly supported scalar function on the
finite central cover \(\widetilde G\), and let \(V\) be a complex Banach
space. The operator `coverMinimalIntegratedAction` on
\(C(\widetilde K,V)\) is given by

\[
   \Pi_\nu(b)f=\int_{\widetilde G} b(g)\pi_\nu(g)f\,d\mu(g).
\]

Joint continuity and compact support give Bochner integrability for a
Borel measure finite on compact sets. For each \(g\), the supremum of the
modulus of the normalized split weight on \(g^{-1}\widetilde K\) bounds
\(\|\pi_\nu(g)\|\). This supremum is continuous in \(g\), so its product
with \(|b(g)|\) is integrable and its integral bounds the operator norm
of \(\Pi_\nu(b)\). Evaluation at \(k\) commutes with the integral.

For a left-invariant measure, the substitution \(g=kx\) gives

\[
   (\Pi_\nu(b)f)(k)=
   \int_{\widetilde G}
     e^{-\nu(H(x^{-1}))}\,b(kx)(\pi_0(x)f)(1)\,d\mu(x),
\]

where \(H\) is the lifted logarithmic split coordinate. The amplitude
as a continuous \(C(\widetilde K,V)\)-valued function of \(x\) has support
in \(\widetilde K^{-1}\operatorname{supp}b\), with closed support understood.
The proof uses `compactTranslateAmplitude` followed by pullback under
inversion on \(\widetilde K\). It expands \(H(x^{-1})\) in a real basis
of the split component and applies `differentiable_exponentialIntegral`
in the corresponding dual coordinates.
`differentiable_coverMinimalIntegratedAction` establishes that the
integrated orbit of each \(f\) is entire in the supremum topology.

The integral uses the normalized induction action and is the
continuous compact-picture operator used in the smoothing argument of
Bernstein and Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §12.1.5, Lemma 12.6.
