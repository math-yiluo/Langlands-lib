# Unimodularity of unramified similitude groups

Let \(C\) be a `SimilitudeModel S n` (`Langlands.BaseChange.Unitary.UnramifiedSimilitude`). Its
adjoint algebra \(R=\prod_{w\in W}M_n(B_w)\) is a finite product of matrix algebras over local
fields \(B_w\). The coefficient conjugation exchanges the factors by an involution
\(w\mapsto\bar w\) of \(W\), with ring isomorphisms \(c_w : B_{\bar w}\to B_w\). The adjoint
is taken for the antidiagonal form \(J\) (`standardForm`). The similitude group \(G\)
(`C.G`) consists of pairs \((X,s)\) with \(X\in R^\times\), \(s\in S^\times\) and
\(X\,X^*=s\) (scalar matrix), and \(K\) (`C.K`) is its hyperspecial subgroup of integral
matrix units. This file shows that \(G\) is unimodular, so every Haar measure on \(G\) is
right invariant. When the coefficients split, `Langlands.BaseChange.Unitary.SimilitudeSplitHaar`
proves right invariance of the normalized Haar measures of the base and extended similitude
groups of an `UnramifiedSimilitudeDatum` (`base_normalizedHaar_isMulRightInvariant`,
`upper_normalizedHaar_isMulRightInvariant`) through the isomorphism with
\(\mathrm{GL}_n\times\mathrm{GL}_1\). The argument here needs no splitting and covers the
quadratic field case.

## Statements

In the namespace `Langlands.BaseChange.Unitary.SimilitudeModel`.

Transposition:

- `involution_apply_apply x w i j`: the entry formula
  \((x^*)_w(i,j)=c_w\bigl(x_{\bar w}(\bar\jmath,\bar\imath)\bigr)\), where \(\bar\imath\) is
  `Fin.rev i`. It holds because \(J\) is the permutation matrix of `Fin.revPerm`.
- `transposeR`, `transposeUnits`, `transposeG`, `transposeHomeomorph`: componentwise
  transposition on \(R\), on \(R^\times\), and on \(G\) (keeping the multiplier), with
  `transposeR_mul`, `transposeR_one`, `transposeR_transposeR`, `involution_transposeR`
  (transposition commutes with the adjoint), `transposeR_scalarMatrix`, `transpose_mem`,
  `transposeG_mul` (\(T(gh)=T(h)T(g)\)), `transposeG_transposeG`, `continuous_transposeG`, and
  `transposeG_eq_of_isDiag` (\(T(g)=g\) when every component of \(g\) is diagonal).
- `involution_apply_fixed x h`: at a fixed index \(\bar w=w\), the \(w\)-component of \(x^*\) is
  the antidiagonal adjoint `AntidiagonalCartan.adjoint Fin.revPerm` of \(x_w\) for the
  conjugation `C.unitary.fixedConj w h` of \(B_w\).

Cartan decomposition with a diagonal middle factor:

- `mixMatrix L A`: given \(L_w\in\mathrm{GL}_n(B_w)\) for all \(w\) and matrices \(A_w\) at the
  fixed indices, the element of \(R\) equal to \(A_w\) at fixed \(w\), to \(L_w\) when
  \(w<\bar w\), and to the \(w\)-component of \((L^{-1})^*\) when \(\bar w<w\), for a chosen
  linear order on \(W\). `mixMatrix_fixed`, `mixMatrix_lt`, `mixMatrix_gt` compute it,
  `mixMatrix_mul_involution` shows \(M\,M^*=1\) when \(A_w A_w^*=1\) at the fixed indices, and
  `mixMatrix_mem_order` shows \(M\) is integral when the \(L_w\) lie in the integral
  \(\mathrm{GL}_n\) and the \(A_w\) have integral entries.
- `scalar_ne_zero`, `component_mul_involution`: a unit multiplier has nonzero image in every
  factor, and the similitude equation holds componentwise.
- `exists_mem_K_of_unitary k hk hko`: an integral \(k\in R\) with \(k\,k^*=1\) is the matrix of
  an element of \(K\) with multiplier \(1\).
- `exists_mem_K_transposeG_fixed g`: for every \(g\in G\) there are \(u_1,u_2\in K\) with
  \(T(u_1gu_2)=u_1gu_2\).

Unimodularity, for `[IsTopologicalRing S] [T2Space S] [NeZero n]`:

- `secondCountableTopology_similitudes`: \(G\) is second countable.
- `modularCharacter_eq_one g`: the modular character of \(G\) is trivial.
- `isMulRightInvariant_of_isHaarMeasure μ`: every Haar measure on \(G\) is right invariant.
- `normalizedHaar_isMulRightInvariant`: in particular `C.normalizedHaar` is right invariant.

## Proof

Transposition commutes with the adjoint by the entry formula, and fixes scalar matrices, so it
maps \(G\) to itself; it is a continuous involutive anti-automorphism of \(G\).

For the Cartan statement, write \(X\) for the matrix of \(g\) and \(s\) for its multiplier, and
order \(W\) through `Finite.equivFin`. For every \(w\), integral row and column operations
(the private lemma `exists_integral_diagonalization` of
`Langlands.Shimura.Unitary.KottwitzSatakeCartanFixedField`) give integral
\(l_w,r_w\in\mathrm{GL}_n(B_w)\) with \(l_wX_wr_w\) diagonal. At a fixed index the component
\(X_w\) satisfies \(X_wX_w^*=s\) for the antidiagonal adjoint, and the antidiagonal Cartan
decomposition `AntidiagonalCartan.antidiagonalCartan` gives integral isometries \(A_w,B_w\)
with \(A_wX_wB_w\) diagonal. The elements `mixMatrix l A` and `mixMatrix r B` lie in \(K\)
(`exists_mem_K_of_unitary`). The product \(Y=u_1gu_2\) is then diagonal at the fixed indices
and at the indices \(w<\bar w\). At an index \(w\) with \(\bar w<w\), the entry formula shows
that \(Y^*_w\) is diagonal because \(Y_{\bar w}\) is. The relation \(Y_wY^*_w=s'\cdot1\) with
\(s'\neq0\) and invertible diagonal \(Y^*_w\) forces \(Y_w\) to be diagonal. So \(Y\) is
fixed by transposition.

The modular character \(\Delta\) of \(G\) is trivial on the compact open subgroup \(K\)
(`Langlands.Haar.modularCharacter_eq_one_of_mem_compactOpen`) and on elements fixed by the
anti-automorphism \(T\) (`Langlands.ModularCharacter.modularCharacter_eq_one_of_anti`). Hence
\(\Delta(g)=\Delta(u_1)^{-1}\Delta(u_1gu_2)\Delta(u_2)^{-1}=1\). Second countability of
\(G\) comes from that of the local fields \(B_w\) through the closed embedding of \(G\) into
\(R^\times\) (`isClosedEmbedding_matrixUnit`). Right invariance of Haar measures follows from
`Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one`.
