# An integral conjugator for the block coordinates of a product algebra

This module supplies the conjugation used by Henniart–Herb, *Automorphic
Induction for GL(n) (over Local Nonarchimedean Fields)*, §7.8 (printed
p. 170), at places where the cyclic algebra \(E\) is a product of copies of a
field \(E'\). There the embedding of \(H' = \mathrm{GL}_{mp}(E')\) into
\(G = \mathrm{GL}_{md}(F)\) obtained by juxtaposing coordinates "does not come
necessarily from an identification [of the rings of integers], but it is
conjugate to such an embedding by an element of \(K_v\)", the maximal compact
subgroup of \(G\). This module proves the corresponding statement for the
restriction embedding of \(\mathrm{GL}_m(E)\): when the bases are integral,
the conjugator relating the two embeddings has entries and inverse entries in
the integers of \(F\).

## Setting

- \(F\) is a field, \(E\) a commutative \(F\)-algebra, \(E'\) a field and an
  \(F\)-algebra, and \(c : E \simeq E'^{\,p}\) an isomorphism of
  \(F\)-algebras.
- \(b\) is a basis of \(E\) over \(F\) indexed by `Fin d`, \(b'\) a basis of
  \(E'\) over \(F\) indexed by `Fin q`, and \(h : mpq = md\).
- `algebraRestrictionEmbedding b m : GL_m(E) → GL_{md}(F)` writes an
  \(E\)-linear map of \(E^m\) in the \(F\)-basis of \(E^m\) obtained from
  \(b\). `compositeBlockEquiv hm c` sends \(\mathrm{GL}_m(E)\) to the Levi
  subgroup \(\mathrm{GL}_m(E')^p\) of the block shape
  `cyclicInductionSplitBlockShape m p hm`, and `leviEmbedding` places the
  blocks on the diagonal of \(\mathrm{GL}_{mp}(E')\). Both come from the module
  `Langlands.BaseChange.CyclicInductionCompositeCoordinates`.

## Results

- `compositeConjugator hm c b b' h`: the change-of-basis matrix in
  \(\mathrm{GL}_{md}(F)\) from the \(F\)-basis of \(E^m\) given by \(b\) to
  the image under \(E'^{\,mp} \simeq E^m\) (the inverse of
  `compositeVectorEquiv hm c`) of the \(F\)-basis of \(E'^{\,mp}\) given by
  \(b'\), reindexed along \(h\).
- `algebraRestrictionEmbedding_eq_compositeConjugator`: for every
  \(\gamma \in \mathrm{GL}_m(E)\),
  \[
    \iota_b(\gamma) = x \cdot \mathrm{reindex}_h\bigl(\iota_{b'}(\mathrm{lev}(c(\gamma)))\bigr) \cdot x^{-1},
    \qquad x = \texttt{compositeConjugator}\ hm\ c\ b\ b'\ h .
  \]
  The proof writes both sides as matrices of the \(F\)-linear map
  \(v \mapsto \gamma v\) of \(E^m\) in two bases. The coordinate
  identification `compositeVectorEquiv hm c` carries \(\gamma\) to the block
  diagonal matrix (`compositeVectorEquiv_mulVec`), and conjugating by the
  change-of-basis matrix relates the two matrices.
- `basis_repr_self_mem`: the coordinates of a basis vector in its own basis
  lie in every subring.
- `compositeConjugator_mem_integralSubgroup`: let \(O \subseteq F\) and
  \(O' \subseteq E'\) be subrings. Assume that an element of \(E'\) lies in
  \(O'\) exactly when its \(b'\)-coordinates lie in \(O\), and that an element
  \(y \in E\) has \(b\)-coordinates in \(O\) exactly when every coordinate
  \(c(y)_k\) lies in \(O'\). Then `compositeConjugator hm c b b' h` lies in
  `GeneralLinearGroup.integralSubgroup (Fin (m * d)) O`: its entries and the
  entries of its inverse lie in \(O\). The entries of the matrix are the
  \(b\)-coordinates of the vectors of the second basis, and those of the
  inverse are the \(b'\)-coordinates of the vectors of the first. Both
  hypotheses say that the two bases span the same \(O\)-lattice, so these
  coordinates lie in \(O\).
- `exists_integral_conj_algebraRestrictionEmbedding_composite` combines the
  last two results.

When \(F\) is a nonarchimedean local field and \(O\) its valuation ring,
`GeneralLinearGroup.integralSubgroup (Fin n) O` is by definition the subgroup
`standardMaximalCompact F n` of the module
`Langlands.BaseChange.NormalizedParabolicConstantTerm`, the group \(K_v\) of
the source.

## Statement

`CyclicInductionCompositeIntegralConjugatorStatement` (universe levels
`u`, `v`, `w` of \(F\), \(E\), \(E'\)) quantifies over all data of the setting,
\(m > 0\), and subrings \(O\), \(O'\) with the two integrality hypotheses of
`compositeConjugator_mem_integralSubgroup`. It asserts that there is
\(x \in\) `GeneralLinearGroup.integralSubgroup (Fin (m * d)) O` with
\(\iota_b(\gamma) = x \cdot \mathrm{reindex}_h(\iota_{b'}(\mathrm{lev}(c(\gamma)))) \cdot x^{-1}\)
for every \(\gamma \in \mathrm{GL}_m(E)\).
`cyclicInductionCompositeIntegralConjugator` proves it by
`exists_integral_conj_algebraRestrictionEmbedding_composite`.

The source works with \(E \simeq E'^{\,p}\) and its integer rings. Here \(p\)
is arbitrary, \(O\) and \(O'\) are arbitrary subrings, and the integrality of
the bases is stated through coordinates, so the statement does not refer to
an integer ring of the algebra \(E\).
