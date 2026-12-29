# Weil indices of orthogonal internal direct sums

The module `Langlands.Endoscopy.LieKernel.WeilOrthogonal` works with a finite-dimensional
vector space `V` with its module topology over a nonarchimedean local field `F` of
characteristic zero and a symmetric nondegenerate bilinear form `B` on `V`.

- By `restrict_nondegenerate`, if the subspaces `W i` span `V` and are mutually
  `B`-orthogonal, then the restriction of `B` to each `W i` is nondegenerate. A vector of
  `W i` orthogonal to `W i` is orthogonal to every `W j` and hence to `V`.
- `weilIndex_halfPhase_eq_prod` shows that **the Weil index of an orthogonal internal direct sum is
  the product of the Weil indices of the summands**. If `V` is the internal direct sum of
  finitely many mutually `B`-orthogonal subspaces `W i`, then for a unitary additive
  character `ψ`
  `γ(x ↦ ψ(B(x, x)/2)) = ∏ i, γ(x ↦ ψ(B(x, x)/2) on W i)`, where `γ` is
  `Langlands.Theta.weilIndex`.

The proof chooses an orthogonal basis of each summand
(`LinearMap.BilinForm.exists_orthogonal_basis`), collects them into an orthogonal basis of
`V` (`DirectSum.IsInternal.collectedBasis`) and applies the diagonal formula
`WeilProof.weilIndex_halfPhase_basis`, which writes the Weil index of a diagonal form as
the product of the Weil indices of the one-dimensional forms `t ↦ ψ(B(b, b) t²/2)`, both to
`V` and to each summand. The two products agree after regrouping the index set as a sigma
type (`Fintype.prod_sigma`).
