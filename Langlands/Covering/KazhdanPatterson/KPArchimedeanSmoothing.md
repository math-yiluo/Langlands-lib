# Archimedean convolution and rapid trace decay

Fix a number field, a rank and a Haar measure on the infinite adelic general linear group. Let `π x` be unitary representations on a common complex Hilbert space indexed by `x` in `E`. For a smooth compact archimedean test `f`, `kpSmoothedKernel` is the family `x ↦ π x (f) ∘ T x`, using `ArchimedeanUnitary.integratedKernel` for the integrated operator. No continuity of the family of representations in `x` is assumed.

Suppose `T x = P x ∘ Q x` with `P x` commuting with the archimedean action. Given any neighbourhood `U` of the identity, `kpSmoothedKernel.factor` expresses the family as a finite sum of

\[
 (\pi_x(a_i) P_x) (\pi_x(b_i) Q_x)
\]

with `a i` supported in `U` and `b i` supported in the topological support of `f`. The same tests work for every `x`. Indeed `SmoothCompactKernel.exists_eq_sum_convolution` applies at the level of test functions. `integratedActionConvolution` takes each convolution to the ordered product, and the vectorwise Bochner integral commutes with the finite sum. Moving `P x` through the integrated action of `b i` gives the formula.

For a normed additive parameter group, `kpSmoothedKernel.rapid` deduces rapid trace pairing decay from rapid Hilbert–Schmidt smoothing of the two families on the indicated supports. It applies `kpRapidTrace_of_comp` to each term and sums in the submodule `kpRapidTrace`. `rapid_of_fixed` specializes to the case `P x ∘ Q x = Q x` with Hilbert–Schmidt hypotheses for all smooth compact tests. One use is a level projector fixing the range of the finite-place operator. These results are internal applications of the convolution and smoothing estimates.
