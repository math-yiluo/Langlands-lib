# The \(GL_n\) block semidirect product and its base change

Let \(R\) be a commutative ring, \(n\) a finite index type with decidable
equality, and \(e:n\to\mathbb Z\) the weights of the diagonal cocharacter.
Write \(P_R,Z_R,U_R\) for the represented block parabolic, Levi and
unipotent groups. `GeneralLinear.blockSemidirectMultiplicationIso` uses
the conjugation action of \(Z_R\) on \(U_R\) to give
\[
U_R\rtimes Z_R \xrightarrow{\ \sim\ } P_R
\]
in `Grp (Over (Spec R))`. Its underlying map is the block multiplication
\((u,z)\mapsto uz\) of `GeneralLinear.blockMultiplicationIso`.

For any morphism \(b:\operatorname{Spec}R'\to\operatorname{Spec}R\),
`GeneralLinear.blockSemidirectBaseChangeIso` is the group scheme isomorphism
\[
b^*(U_R\rtimes Z_R)\xrightarrow{\ \sim\ } U_{R'}\rtimes Z_{R'}.
\]
It composes the pulled-back multiplication isomorphism, the block
parabolic comparison \(b^*P_R\simeq P_{R'}\), and the inverse of
multiplication over \(R'\). The lemma
`GeneralLinear.blockSemidirectBaseChangeIso_hom_comp` expresses the resulting
multiplication square in `Grp (Over (Spec R'))`.

`GeneralLinear.blockSemidirectBaseChangeIso_hom` identifies the underlying
scheme map as
\[
b^*(U_R\times Z_R)\xrightarrow{\ \sim\ }b^*U_R\times b^*Z_R
\xrightarrow{\ \sim\ }U_{R'}\times Z_{R'}.
\]
The first arrow is the inverse of the canonical product comparison for
pullback. The second arrow is the product of the two block subgroup
comparisons. The proof forgets the group laws in the multiplication square
and uses `GeneralLinear.blockMultiplicationIso_hom_baseChange` to compare
the underlying maps after composition with block multiplication over \(R'\).
These isomorphisms induce natural group isomorphisms on all test schemes,
including nonreduced tests. The base morphism is arbitrary.

Conrad–Gabber–Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015),
Example 2.1.1 and its continuation, printed pp. 45–47 (PDF pp. 71–73),
derive the block groups from the weight decomposition and use the
multiplication order \(zu\). Conjugation preserves \(U_R\), so
\(zu=(zuz^{-1})z\) expresses the same decomposition in the order used here.
Source `conrad-gabber-prasad-2015-pseudo-reductive`, SHA-256
`1b77af44c90211db9a3efa50896a3722f4fd2df332b7ce2ec52202eb243e7f54`.
Conrad, *Reductive group schemes* (2014), Theorem 4.1.7(3) and the paragraph
after Example 4.1.9, printed and PDF pp. 113–114, gives the dynamic semidirect
decomposition and the base-change property of the factors. The group scheme
comparison follows by composing the two decomposition isomorphisms across the
represented parabolic comparison. Source `conrad-2014-reductive-group-schemes`,
SHA-256 `1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.
