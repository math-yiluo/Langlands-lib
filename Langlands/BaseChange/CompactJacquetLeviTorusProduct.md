# The factors of a maximal torus contained in a block Levi

Let \(F\) be a field with a topology making it a topological ring, and let
\(M=\prod_i\mathrm{GL}_{n_i}(F)\) be a block Levi of \(\mathrm{GL}_n(F)\).
Let \(m\in M\) be regular semisimple in the ambient group and \(T\) its
ambient centralizer. Each block \(m_i\)
is regular semisimple because its characteristic polynomial divides that
of \(m\). The block centralizers \(T_i\) are the rational maximal tori of
the blocks determined by \(m_i\).
`CompactJacquetLeviTorusProductStatement` gives the topological group
equivalence \(T\simeq\prod_i T_i\), with inverse the block diagonal
embedding, and the equality
\[
  |N_M(T)/T|=\prod_i |N_{\mathrm{GL}_{n_i}(F)}(T_i)/T_i|.
\]

In the Lean proof the ambient centralizer lies in the Levi by coprimality
of the block characteristic polynomials. Commutation in the Levi is
coordinatewise. For the forward normalizer implication one can therefore
test each coordinate on elements supported in a single block. For the
reverse implication, the normalizer condition on the Levi follows
coordinatewise, and conjugation by a Levi element preserves the complement
of the Levi. The group index calculation uses
`ParabolicCosetIndex.relIndex_leviSubgroup_eq_prod`.

This product calculation gives the Levi Weyl multiplicity for the regular
contracting region \(P_m=P\) in Clozel, *The fundamental lemma for stable
base change*, §2.1, pp. 259–262. The calculation applies to every block
diagonal element that is regular semisimple in the ambient group.
