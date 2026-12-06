# Centralizers of Harris diagonal points with a single coincidence

This module describes the centralizer of a diagonal point of the real Harris
group when exactly one pair of eigenvalues coincides. This is the
semisimple centralizer that appears when orbital integrals near such a point
are descended to a rank-one group. The proofs are matrix computations with
the pair blocks of `Langlands.Shimura.Unitary.SignaturePairBlock`.

## Setting

A real point \(g\) of the Harris similitude group has placewise matrices
`pointMatrices D C g τ`, one \(n\times n\) complex matrix for each real place
\(\tau\) of \(E\). At the distinguished place the form has signature
\((n-1,1)\) and at the other places it is definite (`harrisArchimedeanInvolution`).
`normalized σ γ` is the rescaling of \(\gamma\) to multiplier of absolute
value one. `sliceCentralizer D γ` is its centralizer in the subgroup
`normOne σ` of points whose multiplier has absolute value one.

Fix a place \(\tau_0\) and indices \(i<j\) in `Fin n`.

- `harrisPairSignature D C τ₀ i j` is the signature of the form at
  \(\tau_0\) restricted to the coordinates \(i, j\), as given by
  `pairSignature`.
- `harrisPairMatrices τ₀ i j hij B u` is the family of placewise matrices
  with the pair block \(B\) on \(i, j\) at \(\tau_0\) and the diagonal
  entries \(u_\tau\) at all other positions and places. It is compatible
  with products, the identity and sums. `harrisPairMatrices_involution`
  computes its Harris adjoint: it is the family with block
  `signatureAdjoint 2 (harrisPairSignature D C τ₀ i j) B` and entries
  \(\bar u\). `harrisPairMatrices_congr` records that the entries \(u_\tau\)
  at the pair at \(\tau_0\) do not enter.
- `harrisPairPoint B`, for \(B\) in `signatureUnitary 2 (harrisPairSignature D C τ₀ i j)`,
  is the real point of multiplier one whose matrices are the pair block
  \(B\) at \(\tau_0\) and the identity elsewhere
  (`pointMatrices_harrisPairPoint`, `multiplier_harrisPairPoint`).
  `harrisPairNormOneHom` is the resulting homomorphism into `normOne σ`.
- `harrisPairBlock D C τ₀ i j hij g` is the block on \(i, j\) of the matrix
  of \(g\) at \(\tau_0\). It is continuous in \(g\)
  (`continuous_harrisPairBlock`).
- `IsHarrisPairCollision τ₀ i j a` says that \(a_{\tau_0,i}=a_{\tau_0,j}\)
  and that this is the only coincidence among the entries \(a_{\tau,k}\)
  at a common place \(\tau\).

## Results

Let \(\gamma_0\) be a real point such that the matrices of
`normalized σ γ₀` are \(\operatorname{diag}(a_\tau)\), and let
`IsHarrisPairCollision τ₀ i j a` hold.

- `pointMatrices_eq_harrisPairMatrices`: every point of
  `sliceCentralizer D γ₀` has the matrices
  `harrisPairMatrices τ₀ i j hij B u`, where \(B\) is its block at
  \(\tau_0\) and \(u\) its diagonal entries. At \(\tau_0\) this is
  `eq_pairBlock_of_commute` and at the other places `eq_diagonal_of_commute`.
- `harrisPairNormOneHom_mem`: the points `harrisPairPoint B` lie in
  `sliceCentralizer D γ₀`. This uses only \(a_{\tau_0,i}=a_{\tau_0,j}\).
- `multiplier_eq_one_of_harrisPairMatrices`: a point of `normOne σ` with
  matrices of the form `harrisPairMatrices τ₀ i j hij B u` has multiplier
  one, provided there is a real place other than \(\tau_0\) or an index
  outside \(\{i,j\}\). At such a position the similitude equation gives
  \(\lvert u_{\tau,k}\rvert^2=\nu(g)\), so \(\nu(g)\ge 0\), and
  \(\lvert\nu(g)\rvert=1\) on `normOne σ`. The hypothesis excludes only
  \(n=2\) with \(\tau_0\) the only real place. There the matrix with ones off
  the diagonal satisfies \(XJX^{*}J=-1\) for \(J=\operatorname{diag}(1,-1)\)
  and commutes with the scalar matrices.
- `harrisPairBlockHom`: under the same proviso, taking the block at
  \(\tau_0\) is a homomorphism from `sliceCentralizer D γ₀` to the unitary
  group `signatureUnitary 2 (harrisPairSignature D C τ₀ i j)` of the
  restricted form. The block is unitary by `harrisPairMatrices_involution`
  and multiplier one, and its inverse is the block of the inverse point.
  `continuous_harrisPairBlockHom` proves continuity. The inverse is
  continuous because on the unitary group it is the restricted adjoint, a
  linear map.
- `harrisPairCentralizerHom` is `harrisPairNormOneHom` with values in
  `sliceCentralizer D γ₀`. By
  `harrisPairBlockHom_comp_harrisPairCentralizerHom`, the block
  homomorphism is a left inverse of it.
- `pointMatrices_conj_eq_harrisPairMatrices`: let the matrices of
  `normalized σ γ` be \(\operatorname{diag}(d_\tau)\) and let \(g\) lie in
  `sliceCentralizer D γ₀`. Then the matrices of
  \(g^{-1}\,\delta_\gamma\,g\) are the pair-block family with block
  \(B_{g^{-1}}\operatorname{diag}(d_{\tau_0,i},d_{\tau_0,j})B_g\) and
  diagonal entries \(d\). Here \(\delta_\gamma\) is `normalized σ γ` and
  \(B_h\) is `harrisPairBlock` of \(h\). So conjugation by the centralizer
  only moves the \(2\times 2\) block on the pair at \(\tau_0\). The other
  diagonal entries are unchanged because the diagonal entries of
  \(g^{-1}\) and \(g\) are inverse to each other there.

## The packaged statement

`HarrisPairCentralizerStatement D C` collects these results. Fix a place
\(\tau_0\), indices \(i<j\) and a point \(\gamma_0\) such that the matrices of
`normalized σ γ₀` are \(\operatorname{diag}(a_\tau)\) with
`IsHarrisPairCollision τ₀ i j a`. Suppose there is a real place other than
\(\tau_0\) or an index outside \(\{i,j\}\). Then the statement gives
homomorphisms \(\beta\) from `sliceCentralizer D γ₀` to
`signatureUnitary 2 (harrisPairSignature D C τ₀ i j)` and \(\iota\) back with
these properties:

- \(\beta\) is continuous and \(\beta\circ\iota\) is the identity;
- the matrices of \(\iota(B)\) are `harrisPairMatrices τ₀ i j hij B 1`;
- every \(g\) in the centralizer has the matrices
  `harrisPairMatrices τ₀ i j hij (β g) u`, where \(u\) consists of the
  diagonal entries of the matrices of \(g\);
- for every real point \(\gamma\) whose normalized point has matrices
  \(\operatorname{diag}(d_\tau)\), and every \(g\) in the centralizer, the
  matrices of \(g^{-1}\,\delta_\gamma\,g\) are
  `harrisPairMatrices τ₀ i j hij` applied to the block
  \(\beta(g^{-1})\operatorname{diag}(d_{\tau_0,i},d_{\tau_0,j})\beta(g)\) and the
  entries \(d\).

`harrisPairCentralizer` proves it with \(\beta\) = `harrisPairBlockHom` and
\(\iota\) = `harrisPairCentralizerHom`.
