# Wing charts in a fixed splitting: proof

`Langlands.Endoscopy.ClassicalTits.Even.wingStatement` proves
`Even.WingStatement` of `TitsEvenWing`. The auxiliary lemmas are in the
namespace `Langlands.Endoscopy.ClassicalTits.Even.RootChange`.

Write \(\sigma\) for `swapLast n`, the sign change of the last axis,
\(n(a)\) for `matrix .even K a`, \(S_r\) for `splitting m d r hr` and
\(R_r(g)=S_r^{-1}\,g\,S_r\) for the reading of `fullFrame m d r hr`.

## The diagram involution on prescribed matrices

Every positive coroot of type D is \(\pm e_u\pm e_v\) with \(u\neq v\)
(`positive_even_cases`). The sign change \(\sigma\) only changes the sign of
the last coordinate, and a case check of the positivity condition `PairPos`
shows that it permutes the positive coroots of type D (`swapLast_act_mem`).
No coroot is both positive and negative (`neg_not_mem`). So the sets
`returning .even` that the product formula `matrixProduct` of
`TitsMatrixProof` takes for \(\sigma\) and any \(a\), in either order, are
empty, and the torus correction of that formula is the identity
(`torus_zero`). This gives

\[
 n(a)\,n(\sigma)=n(a\sigma),\qquad n(\sigma)\,n(a)=n(\sigma a)
\]

(`matrix_mul_swapLast`, `swapLast_mul_matrix`), hence
\(n(\sigma)\,n(a)\,n(\sigma)=n(\sigma a\sigma)\) (`swapLast_conj`) and,
with `Pinning.matrix_id`, \(n(\sigma)^2=1\) (`swapLast_mul_self`).

## Change of root

Replacing \(r\) by \(-r\) changes only the sign of the second middle row of
`wingBasis`, so \(W(-r)=\varepsilon\,W(r)\) with \(\varepsilon\) the matrix
`epsilonMatrix m` (`wingBasis_neg`). The lemma
`epsilonMatrix_mul_wingBasis` of `TitsEvenEpsilonProof` turns this into

\[
 S_{-r}=S_r\,P,
\]

where \(P\) is `swapMatrix m`, the exchange of the two middle basis vectors
(`splitting_neg`). By `matrix_swapLast` and `componentMatrix_swapLast` of
`TitsEvenEpsilonProof`, the matrix of \(P\) is \(n(\sigma)\)
(`swapMatrix_val`). Since \(n(\sigma)^2=1\), \(P\) is its own inverse and

\[
 R_{-r}(g)=n(\sigma)\,R_r(g)\,n(\sigma)
\]

(`read_neg`). Conjugation by \(n(\sigma)\) is an involution of the matrix
ring that carries \(n(a)\) to \(n(\sigma a\sigma)\), so
\(R_r(g)=n(a)\) holds exactly when \(R_{-r}(g)=n(\sigma a\sigma)\)
(`read_iff`). This is the first clause.

## Erasing the final wing

Let the last cut of \(s\) be \(m\). The lemma
`EvenOrthogonal.MatrixModel.standardParabolic_M` of
`EvenOrthogonalLeviProof` writes the Levi of `standardParabolic F s` as the
image of `s.connectedM` in the matrix model. The clause of
`EvenOrthogonal.standardFlagStatement` for flags with last cut \(m\) gives
`s.connectedM = s.eraseWing.connectedM`, so the two Levi subgroups agree.
For the full group, `stableFlag s` and `stableFlag s.eraseWing` coincide by
their definitions when the last cut is \(m\), hence so do `fullM s` and
`fullM s.eraseWing` (`eraseWing_levi`). This is the second clause.

## Wing charts in a fixed splitting

Let \(w,w'\) be the source and target wings and \(r_0\) the image of \(w\)
in \(K\). Then \(r_0^2=d\), so \(r_0=r\) or \(r_0=-r\), and
\(w'^2=w^2\) gives \(w'=w\) or \(w'=-w\). By `turned_iff`, the element
`turn ⟨c, some w⟩ r` is \(\sigma\) when \(w\) maps to \(-r\)
(`turn_of_eq_neg`) and the identity when \(w\) maps to \(r\)
(`turn_of_eq`; here \(r\neq 0\) and characteristic zero exclude
\(r=-r\)). The same holds for \(w'\).

The wing clause of `ActionStatement` of `TitsEvenAction`, proved by
`actionStatement` in `TitsEvenActionProof`, is applied in the splitting of
\(r_0\), to which \(w\) maps. Take the sign \(o=0\) if \(w'=w\) and \(o=1\)
if \(w'=-w\), and a signed permutation \(a'\) that \(B\) corresponds to with
residual sign zero. The clause gives an element \(g'\) with
\(R_{r_0}(g')=n(a')\) for \(o=0\), \(R_{r_0}(g')=n(\sigma a')\) for
\(o=1\), and with the wing conjugation property. The reading \(R_{r_0}\) is
injective, since extension of scalars and conjugation by \(S_{r_0}\) are
injective (`read_injective`). So if \(R_{r_0}(g)\) is the same prescribed
matrix, then \(g=g'\) and \(g\) has the wing conjugation property. The
frames of equal roots are identified by `fullFrame_congr`. The four cases
are:

| \(r_0\) | \(w'\) | \(B\) corresponds to | \(o\) | \(a'\) | reading used |
|---|---|---|---|---|---|
| \(r\) | \(w\) | \(a\) | 0 | \(a\) | \(R_r(g)=n(a)\) |
| \(r\) | \(-w\) | \(\sigma a\) | 1 | \(\sigma a\) | \(R_r(g)=n(a)=n(\sigma\sigma a)\) |
| \(-r\) | \(w\) | \(\sigma a\sigma\) | 0 | \(\sigma a\sigma\) | \(R_{-r}(g)=n(\sigma a\sigma)\) |
| \(-r\) | \(-w\) | \(a\sigma\) | 1 | \(a\sigma\) | \(R_{-r}(g)=n(\sigma a\sigma)\) |

In the last two rows the reading in the splitting of \(-r\) comes from the
first clause. This proves the third clause.

The splitting and representatives are those of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.7 and Appendix A.3.
