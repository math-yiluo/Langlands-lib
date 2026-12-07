# Block coordinates for a cyclic algebra that is a product of fields

Let \(E\) be an \(F\)-algebra with an \(F\)-algebra isomorphism
\(c : E \simeq E'^{\,p}\) onto a product of \(p\) copies of a field
\(E'\). This module records how \(c\) turns the general linear group
\(\mathrm{GL}_m(E)\) into the standard Levi subgroup
\(\mathrm{GL}_m(E')^p\) of \(\mathrm{GL}_{mp}(E')\). This is the situation of
Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)*, §7.8 (printed p. 170), at a place where the cyclic algebra
splits partially as \((E')^p\) with \(d = pq\).

- `compositeBlockEquiv hm c` is the group isomorphism
  \(\mathrm{GL}_m(E) \simeq \prod_{k} \mathrm{GL}_m(E')\) applying the
  \(k\)-th coordinate of \(c\) to the entries; its blocks form an element
  of the Levi of `cyclicInductionSplitBlockShape m p hm`.
- `compositeVectorEquiv hm c` is the \(F\)-linear isomorphism
  \(E^m \simeq E'^{\,mp}\) whose coordinate at block \(k\) and row \(a\) is
  the \(k\)-th coordinate of \(c\) of the \(a\)-th entry
  (`compositeVectorEquiv_index`).
- `compositeVectorEquiv_mulVec` shows that this isomorphism intertwines
  the action of \(\gamma\) on \(E^m\) with the action of the block diagonal
  element `leviEmbedding` of the blocks of \(\gamma\) on \(E'^{\,mp}\). The
  auxiliary `leviEmbedding_indexEquiv` reads the entries of a block
  diagonal element through the block index equivalence.
- `exists_conj_algebraRestrictionEmbedding_composite` is the main result.
  For bases \(b\) of \(E\) over \(F\) (of size \(d\)) and \(b'\) of \(E'\) over
  \(F\) (of size \(q\)), and \(mpq = md\), one element \(x\) of
  \(\mathrm{GL}_{md}(F)\) satisfies, for every \(\gamma \in \mathrm{GL}_m(E)\),
  \[
    \mathrm{Res}_b(\gamma) = x \,\mathrm{reindex}\bigl(\mathrm{Res}_{b'}
      (\mathrm{lev}(\text{blocks of }\gamma))\bigr)\, x^{-1}.
  \]
  Here \(\mathrm{Res}_b\) is `algebraRestrictionEmbedding b m` and
  \(\mathrm{Res}_{b'}\) is `algebraRestrictionEmbedding b' (m * p)`. The
  conjugator \(x\) is the change of basis from the column basis of
  \(b\) to the transport by `compositeVectorEquiv` of the column basis of
  \(b'\). It does not depend on \(\gamma\). This is the embedding of
  \(\mathrm{GL}_{mp}(E')\) into \(\mathrm{GL}_n(F)\) in Henniart–Herb §7.8
  (printed p. 170), which agrees with the embedding of
  \(\mathrm{GL}_m(E)\) up to conjugation.

The proof writes both restriction embeddings as matrices of
\(F\)-linear maps (`algebraRestrictionMatrixAlgHom_eq_toMatrix`,
`AuxiliaryTransfer.toMatrixAlgEquiv_eq_toMatrix`). The intertwining
property identifies the matrix of \(\gamma\) in the transported basis
with the restriction of the block diagonal element. Then
`basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix` changes the
basis.
