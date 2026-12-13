# Right translation by local radical elements and rank-two Whittaker coefficients

The module `KPRankTwoRadicalWhittakerInvariance` shows that right translation by an element of
the lifted unipotent radical of the Borel subgroup of the local cover of
\(\mathrm{GL}_2(K_v)\), at a finite place \(v\), leaves the Whittaker coefficient of a
left-invariant function unchanged at the points \(h\) of a region
\(|a_v(h)/b_v(h)|_v\le c\). This is the invariance used in the equivariance part of
Kazhdan–Patterson Theorem II.3.1 b) (*Metaplectic forms*, pp. 130–131), where a vector of the
local theta representation is replaced, modulo the span of the vectors \(R(n)x-x\) with \(n\)
in the local unipotent radical, by a multiple of itself.

## Adeles supported at one place

* The proof uses `kpAdele_ext` from [KPComplexLiftHeight](KPComplexLiftHeight.md).
  Two adeles with the same component at every place are equal.
* `mul_kpAdeleSingle`, `kpAdeleSingle_mul`: if \(\mathbf 1_w(y)\) denotes the adele supported at
  the place \(w\) with component \(y\) (`kpAdeleSingle w y`), then
  \(a\,\mathbf 1_w(y)=\mathbf 1_w(a_w y)\) and \(\mathbf 1_w(y)\,a=\mathbf 1_w(y\,a_w)\).
* `exists_pos_kpAdeleSingle_eq_one`: a continuous additive character \(\psi\) of
  \(\mathbb A_K\) is trivial on the adeles \(\mathbf 1_v(y)\) with \(\|y\|<\delta\), for some
  \(\delta>0\) depending on the finite place \(v\). The proof applies the local constancy of
  continuous characters of the nonarchimedean completion
  (`HarmonicAnalysis.isLocallyConstant_of_continuous_addChar`) to
  \(y\mapsto\psi(\mathbf 1_v(y))\).
* `norm_finitePlaceCompletionRingEquiv_mul_lt`: if \(\|a/d\|_v\le c\) with \(c>0\),
  \(dd'=1\) and \(\|t\|_v<M\), then \(\|a\,t\,d'\|_v<cM\). Here \(\|\cdot\|_v\) is the norm of
  the finite completion, read through `finitePlaceCompletionRingEquiv v`.

## Local radical elements in the adelic cover

The section on the finite place `v` works with the local cover
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle` of \(\mathrm{GL}_2(K_v)\) and its inclusion
`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` into the adelic cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`.

* `singletons_two_eq_twoBlock`: the block shape of the Borel subgroup of \(\mathrm{GL}_2\) is the
  two-block shape \((1,1)\).
* `exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpBorelRadical`: for local splitting data
  \(D_v\) and \(x\) in the lifted unipotent radical `kpBorelRadical` of the Borel subgroup,
  there is \(t\in K_v\) such that for every lift \(L\) of the adelic upper unipotent radical
  (`IsUnipotentLift` for the shape \((1,1)\)) the image of \(x\) in the adelic cover is
  \(L\begin{pmatrix}1&\mathbf 1_v(t)\\0&1\end{pmatrix}\). The proof rewrites the Borel radical as
  the radical of the two-block parabolic of shape \((1,1)\). Its elements are lifts of block
  matrices (`exists_kpTwoBlockRadicalLift_eq`), and their images in the adelic cover are given
  by `kpFinitePlaceAdelicEmbedding_kpTwoBlockRadicalLift`.

## A uniform region of invariance

`exists_pos_borelWhittakerCoefficient_rightTranslate_single_eq` works with a group \(E\) and a
homomorphism \(p:E\to\mathrm{GL}_2(\mathbb A_K)\) whose kernel is central and killed by a positive
integer. Let \(U\) be a family of lifts of the unipotent radicals, compatible with the lift
\(s\) of the rational points. Let \(\psi\) be a continuous additive character of
\(\mathbb A_K\) trivial on \(K\), let \(v\) be a finite place and \(T\) a finite subset of
\(K_v\). The theorem gives \(c>0\) with the following property. Let \(h\in E\) have diagonal
projection \(P=p(h)\) with \(\|P_{00,v}/P_{11,v}\|_v\le c\), let \(t\in T\), and let
\(\varphi\) be left invariant under \(s\). Then the right translate of \(\varphi\) by
\(U\begin{pmatrix}1&\mathbf 1_v(t)\\0&1\end{pmatrix}\) has the same Whittaker coefficient
(`borelWhittakerCoefficient`) at \(h\) as \(\varphi\).

The proof takes \(\delta\) from `exists_pos_kpAdeleSingle_eq_one`, \(M=1+\sum_{t\in T}\|t\|\)
and \(c=\delta/M\). By `borelWhittakerCoefficient_rankTwo_rightTranslate_lift_eq` it suffices
that \(\psi(P_{00}\,\mathbf 1_v(t)\,(P^{-1})_{11})=1\). This adele is
\(\mathbf 1_v(P_{00,v}\,t\,(P^{-1})_{11,v})\), and \((P^{-1})_{11}=P_{11}^{-1}\)
(`diagonal_mul_inv_diagonal_entries`). Hence its component has norm less than \(cM=\delta\) by
`norm_finitePlaceCompletionRingEquiv_mul_lt`.

## Central torus elements near the walls

`exists_pos_borelWhittakerCoefficient_mul_center` uses the setting of the previous section and,
in addition, a lift \(l\) of the upper unipotent adelic matrices compatible with \(U\) and
\(s\), and a character \(\psi\) trivial on \(K\). Let \(V\) be a genuine smooth representation of
a cover of \(\mathrm{GL}_2(F_v)\) whose normalized Borel Jacquet module is isomorphic to the torus
representation of the inducing data \(P\). Let \(j\) map the local cover into \(E\), and let
\(T\) map \(V\) into continuous functions on \(E\) left invariant under \(s\), with
\(T(V(g)x)=R(j(g))\,T(x)\). Assume that \(j\) carries every element of the lifted Borel radical
to \(U\begin{pmatrix}1&\mathbf 1_v(t)\\0&1\end{pmatrix}\) for some \(t\in K_v\). For a central
element \(z\) of the covered torus and \(x\in V\) the theorem gives \(c>0\) such that
\[
W(Tx)(h\,j(z))=\omega(z)\,\delta_B^{1/2}(z)\,W(Tx)(h)
\]
for every \(h\) with diagonal projection \(P\) and \(\|P_{00,v}/P_{11,v}\|_v\le c\). Here
\(\omega\) is the central character of \(P\) and \(W\) is `borelWhittakerCoefficient`.

The proof takes the finite set \(A\) of radical elements from
`exists_finset_borelWhittakerCoefficient_mul_center`. It writes \(j(a)\), \(a\in A\), as the lift
of the unipotent matrix with upper entry \(\mathbf 1_v(t_a)\), and takes \(c\) from
`exists_pos_borelWhittakerCoefficient_rightTranslate_single_eq` for the finite set of the
\(t_a\).
