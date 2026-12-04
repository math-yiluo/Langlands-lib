# The congruence–Lie homomorphism under a ramified coefficient extension

Let \(R\to A\) be a map of local domains, with fraction fields \(K\to B\)
compatible with it, such that the maximal ideal \(\mathfrak m_R\) is sent
into \(\mathfrak m_A^{e}\) for a positive integer \(e\) (for example the
integers of a finite extension of ramification index \(e\), or of the
maximal unramified extensions of such an extension). The module shows that
the congruence–Lie homomorphism of a smooth integral model (KP Proposition
A.5.19) is compatible with base change along \(R\to A\) when the levels are
multiplied by \(e\). The Library's
`IntegralModel.congruenceLieHom_baseChange` is the same statement for a
local homomorphism with the levels unchanged.

## Main statement

`IntegralModel.CongruenceLieRamifiedCompatibilityStatement` (universe
parameter `u`, proved by `IntegralModel.congruenceLieRamifiedCompatibility`)
assumes \(R\), \(K\), \(A\), \(B\) as above with
\((\mathfrak m_R)A\subseteq\mathfrak m_A^{e}\) (hypothesis `he`), an
affine group \(G\) over \(K\), a smooth integral model \(M\) of \(G\) over
\(R\), and positive levels \(n\le m\le 2n\). It concludes

`((M.baseChange A B).congruenceLieHom _ (scaled_le e h) (scaled_two_mul_le e hm)).comp
    (M.congruenceSubgroupExtendScaled A B e he n) =
  ((M.scaledLieLatticeQuotientMap (M.baseChange A B) (GenericLie.baseChange R A G) _ e he n m)
    .toAddMonoidHom.toMultiplicative).comp (M.congruenceLieHom hM h hm)`.

In words: for \(g\) in the level-\(n\) congruence subgroup \(M_n\) of
\(G(K)\), the image of \(g\) in \(G(B)\) lies in the level-\(en\) congruence
subgroup of the base-changed model, and its congruence–Lie class in
\(\mathfrak m_A^{en}L_A/\mathfrak m_A^{em}L_A\) is the image of the class of
\(g\) in \(\mathfrak m_R^{n}L/\mathfrak m_R^{m}L\) under the generic tangent
extension, where \(L\) and \(L_A\) are the Lie lattices of \(M\) and of its
base change.

The theorem `IntegralModel.congruenceLieHom_baseChangeScaled` is the same
result with the hypotheses as arguments.

## Definitions

- `scaled_le e h : e * n ≤ e * m` and `scaled_two_mul_le e hm`: the level
  conditions \(n\le m\) and \(m\le 2n\) after multiplying by \(e\).
- `map_maximalIdeal_pow_le_scaled`: \((\mathfrak m_R^{n})A\subseteq
  \mathfrak m_A^{en}\) from \((\mathfrak m_R)A\subseteq\mathfrak m_A^{e}\).
- `scaledCongruenceRingMap f e he n` (and the algebra map
  `scaledCongruenceRingAlgHom`): the induced ring map
  \(R/\mathfrak m_R^{n}\to A/\mathfrak m_A^{en}\).
- `scaledLieLatticeQuotientMap M N d hL e he n m`: for a semilinear map
  \(d\) of generic Lie algebras with \(d(L_M)\subseteq L_N\), the induced
  map \(\mathfrak m_R^{n}L_M/\mathfrak m_R^{m}L_M\to
  \mathfrak m_A^{en}L_N/\mathfrak m_A^{em}L_N\).
- `congruenceSubgroupExtendScaled M A B e he n`: the generic field
  extension \(G(K)\to G(B)\) restricted to \(M_n\to(M_A)_{en}\)
  (`baseChange_mem_congruenceKernelAt_scaled` shows that an integral
  section trivial modulo \(\mathfrak m_R^{n}\) has base change trivial
  modulo \(\mathfrak m_A^{en}\)).
- `congruenceKernelExtendScaled`: the map of square-zero reduction kernels
  from the transition ideal \(\mathfrak m_R^{n}/\mathfrak m_R^{m}\) of
  \(R/\mathfrak m_R^{m}\) to that of \(A/\mathfrak m_A^{em}\).

## Proof

The proof follows the unramified case in
`IntegralModel/CongruenceLieUnramifiedProof` with every level on the
\(A\)-side multiplied by \(e\). The congruence–Lie homomorphism factors as
reduction to the square-zero kernel of the transition ideal followed by the
ideal–Lie tensor comparisons (`congruenceLieHom_apply`). Reduction commutes
with the scaled extension (`congruenceReductionToKernel_extendScaled`, by
comparing the two pullback squares over \(\operatorname{Spec}\) of the
congruence rings). On tangent points the scaled kernel extension is the
tangent point of the image of the ideal element
(`congruenceKernelExtendScaled_tangentPoint`), so under the tensor
comparisons it is the generic tangent extension on pure tensors
\(a\otimes X\mapsto a\cdot X\) (`congruenceLieTensorEquiv_extendScaled`,
using `lieMap_baseChange`), and by additivity on all tensors.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
A.5.19, printed pp. 641–642 (PDF pp. 672–673): part (1) is the
congruence–Lie isomorphism of a smooth model, part (2) its compatibility
with restriction of scalars along a finite separable extension of
ramification degree \(e\), where level \(n\) below corresponds to level
\(en\) above, and part (3) the homomorphism \(G_n\to\mathfrak m^{n}L/
\mathfrak m^{m}L\) for \(n\le m\le 2n\); Remark A.5.20, printed p. 643
(PDF p. 674). The base change form proved here, for an arbitrary
coefficient extension \(R\to A\) with
\((\mathfrak m_R)A\subseteq\mathfrak m_A^{e}\), is derived; it is the
level-scaled analogue of the Library's unramified compatibility. Registered
text: `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
