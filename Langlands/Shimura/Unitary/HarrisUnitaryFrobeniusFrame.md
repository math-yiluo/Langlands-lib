# A frame of the real Lie model invariant under the compact subgroup

The module `Langlands.Shimura.HarrisUnitaryFrobeniusFrame` (file
`Langlands/Shimura/Unitary/HarrisUnitaryFrobeniusFrame.lean`) gives a spanning family
\(X_k\) of the real Lie model \(\mathfrak s=\)`HarrisUnitaryLieModel n I d` of the Harris norm-one
group, the skew elements \(\sigma X=-X\) of \(M=\prod_{i\in I}M_n(\mathbb C)\). Its "sum of
squares" \(\sum_kX_k\otimes X_k\) is invariant under conjugation by unitary elements. It
serves to build a Laplacian commuting with the compact subgroup
(`HarrisUnitaryCompactLaplacian`).

## A contraction lemma

`sum_bilinear_comp_isometry`: let \(B\) be a symmetric real bilinear form on \(M\) and
\((f_k)\) a finite family with \(\sum_kB(x,f_k)f_k=x\) for all \(x\). Let \(A\) be an
invertible linear map (with right inverse \(A'\)) preserving \(B\). Then for every bilinear map
\(\beta\),
\[
  \sum_k\beta(Af_k,Af_k)=\sum_k\beta(f_k,f_k).
\]
Both sides equal \(\sum_{l,m}B(f_l,f_m)\,\beta(f_l,f_m)\), obtained by expanding \(Af_k\) in the
family and using that \(A\) preserves \(B\).

## The Frobenius frame

- `harrisFrobeniusForm n I`: the real form \(B(X,Y)=\mathrm{Re}\sum_i\mathrm{tr}(X_i^*Y_i)\). It is
  symmetric (`harrisFrobeniusForm_comm`). It is invariant under \(X\mapsto wXu\) for \(uw=1\)
  and \(u^*=w\) (`harrisFrobeniusForm_conj`).
- `harrisFrobeniusBasis n I k`: the real basis \(E^i_{ab}\) and \(\sqrt{-1}\,E^i_{ab}\) of \(M\).
  It is orthonormal in the sense of `sum_harrisFrobeniusForm_basis`:
  \(\sum_kB(W,f_k)f_k=W\).
- `harrisLieProj n I d`: the projection \(W\mapsto\tfrac12(W-\sigma W)\) of \(M\) onto
  \(\mathfrak s\). It is the identity on \(\mathfrak s\) (`harrisLieProj_coe`) and commutes with
  conjugation \(W\mapsto wWu\) when \(\sigma u=w\) (`harrisLieProj_conj`).
- `harrisLieConj n I d hσ`: the conjugation \(X\mapsto wXu\) of \(\mathfrak s\) for \(\sigma u=w\)
  (`conj_mem_harrisUnitaryLieModel`).
- `harrisLieFrame n I d k`: the projections \(X_k=\tfrac12(f_k-\sigma f_k)\) of the Frobenius
  basis. They span \(\mathfrak s\) (`span_harrisLieFrame`): every \(X\in\mathfrak s\) is
  \(\sum_kB(X,f_k)X_k\), by projecting the expansion of \(X\).
- `sum_harrisLieFrame_conj`: let \(u\) be unitary, with \(uw=wu=1\), \(u^*=w\) and
  \(\sigma u=w\). Then for every bilinear map \(\beta\) on \(\mathfrak s\),
  \(\sum_k\beta(wX_ku,wX_ku)=\sum_k\beta(X_k,X_k)\). The proof applies
  `sum_bilinear_comp_isometry` to the conjugation \(A(W)=wWu\) of \(M\), which preserves the
  Frobenius form. It uses the bilinear map \(\beta\) composed with the projection, since the
  projection commutes with \(A\).
