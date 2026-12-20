# The compact torus factor under a prime power action

For local tori \(T/F\) and \(U/E\), `TorusFixedPoints T U n` consists
of a homomorphism \(i:T(F)\to U(E)\) which is a closed embedding and a
continuous endomorphism \(\sigma\) of \(U(E)\) with \(\sigma^n=1\)
whose fixed group is the image of \(i\). This describes the topological
properties used from an extension of points and a cyclic Galois action.
Their existence is an input.

Suppose \(F\) and \(E\) have the same residue characteristic and
\(n=\ell^r\) for a prime \(\ell\). `TorusFixedPoints.compactOrder_modEq`
proves
\[
  [K_U:P_U] \equiv [K_T:P_T]\pmod{\ell},
\]
where \(K\) is the common norm kernel of the rational characters
and \(P\) the subgroup of topologically unipotent points. These
indices are the denominators `LieSumData.compactOrder` in the
positive subgroup normalization of local class counts.

The proof uses `torusNormKernelCompactness` and
`compactSubgroup_le_rationalCommonNormKernel`. Continuous images of
compact subgroups are compact, and the preimage of a compact subgroup
under a closed embedding is compact. Thus \(i^{-1}(K_U)=K_T\) and
\(\sigma\) preserves \(K_U\). By the embedding property, the defining
power sequence converges to the identity in the source exactly when
its image does in the target, so \(i^{-1}(P_U)=P_T\). The restriction
of \(\sigma\) to \(K_U\) has fixed points \(i(K_T)\).

The rational point topology gives first countability and Hausdorffness
on \(K_U\). Openness and the convergence criterion on its positive
subgroup give `PowerKernel`, and finiteness of the index follows from
`compactOrder_pos`. The congruence now follows from `PowerKernel.index_modEq`.
