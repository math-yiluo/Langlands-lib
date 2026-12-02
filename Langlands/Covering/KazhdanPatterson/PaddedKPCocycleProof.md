# Equality of the padded and normalized Kazhdan–Patterson cocycles

`paddedKPCocycle` proves `PaddedKPCocycleStatement` at universe `u`. It
uses the central type A Steinberg kernels for \(\mathrm{SL}_{r+1}(F)\)
and \(\mathrm{SL}_{r+s+1}(F)\), with \(r>0\). The coefficient maps on
these kernels send each torus defect at \((x,y)\) to \(H(x,y)^{-1}\),
where \(H\) is bimultiplicative and \(H(x,y)H(y,x)=1\). The commutative
coefficient group \(A\) is killed by \(n\), whose image in \(F\) is
nonzero. The restriction to the original block uses injectivity of the
torus-quotient projection at rank \(r\).

Write the padding tuple as \((t_0,\dots,t_s)\) with \(\sum_i t_i=-1\), and set
\(S=\sum_{i<s}t_i\) and \(P=\sum_{i<j<s}t_it_j\). The partial padding
\(p(g)=\operatorname{diag}(g,(\det g)^{t_0},\dots,(\det g)^{t_{s-1}})\)
has determinant \((\det g)^{1+S}\). The ordinary determinant embedding
appends its inverse, the required last coordinate because \(t_s=-1-S\).
In Lean this factorization is `paddedDeterminantCocycle_snoc_apply`.

Let \(B=H(\det g,\det h)\) and let \(\sigma_m^0\) denote the
parameter-zero cocycle in general linear rank \(m\). The ordered
two-block formula `steinbergKPCocycle_zero_blockProduct` gives
\[
\sigma_{r+s}^0(p(g),p(h))=\sigma_r^0(g,h)\,B^P\,B^S.
\]
Here `blsBlockRestriction` identifies the ambient restriction to the
first block with \(\sigma_r^0\). The second block is diagonal, so
`steinbergKPCocycle_diagonal` and the identities for order-preserving
diagonal insertion and determinant powers give \(B^P\). The forward
mixed term is \(H(\det g,(\det h)^S)=B^S\). The formulas also cover
\(s=0\), when the retained diagonal block is empty.

The direct special-linear pullback multiplies this equation by the inverse
determinant symbol \(H(\det p(g),\det p(h))^{-1}=B^{-(1+S)^2}\), using
`steinbergBruhatSLCocycle_pullback` and bimultiplicativity. Thus the
exponent relative to \(\sigma_r^0\) is
\[
P+S-(1+S)^2=-1+P+St_s=-1+\sum_{i<j}t_it_j.
\]
Lean uses `paddingExponent_snoc_eq_retained` for this identity. The
definition of `steinbergKPCocycle` measures the power relative to the
direct pullback in rank \(r\) as \(c+1\), so the final rewrite compares
the padding exponent plus one with \(c+1\). For any
\(c\equiv -1+\sum_{i<j}t_it_j\pmod n\), these exponents differ by a
multiple of \(n\), and \(B^n=1\) gives pointwise equality.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, §0.1, printed
  p. 41 (PDF p. 8) for the twist modulo \(n\) and printed p. 43 (PDF p. 10)
  for the determinant padding and its exponent. The retained journal
  edition is `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
  `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  [Kazhdan and Patterson](https://www.numdam.org/articles/10.1007/BF02698770/)
- W. D. Banks, J. Levy and M. R. Sepanski, *Block-compatible metaplectic
  cocycles*, §3, printed p. 146 (PDF p. 16) for the determinant
  normalization and Lemma 1, Corollary 9 on printed pp. 154–155 (PDF
  pp. 24–25) for restriction, and Theorem 11 on printed pp. 156–157 (PDF
  pp. 26–27) for the block formula. The Lean theorem uses the normalized
  Bruhat sections of Banks, Levy and Sepanski with \(H^{-1}\) as the symbol
  in their convention.
  The retained journal edition is `banks-levy-sepanski-1999-block-compatible`,
  SHA-256 `328a218c96be42f879ab31b299e260cff3932ca5cef330ab0eb7046905a5f35e`.
  [Banks, Levy and Sepanski](https://doi.org/10.1515/crll.1999.507.131)
