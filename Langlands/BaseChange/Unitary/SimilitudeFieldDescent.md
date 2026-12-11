# Descent of conjugacy for unitary similitudes in the quadratic field case

Notation as in `Langlands.BaseChange.Unitary.SimilitudeFieldLevelTopology`: \(F\) a nonarchimedean
local field of characteristic zero, \(\breve F\) the fraction field of `Integers F`, \(D\) an
`UnramifiedSimilitudeDatum F n` with base similitudes \(G_F\) (`D.base.G`), extended similitudes
\(G_L\) (`D.upper.G`), base change \(b\) (`D.baseChange`) and norm \(N\) (`D.norm`), and \(P\) a
`FieldCompletedCoordinates D` with completed coordinates \(\Psi\) = `P.groupMap` into
\(A=\bigl(\mathrm{GL}_n(\breve F)\times\breve F^\times\bigr)^{k+1}\).

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
§1, printed pp. 240–244 (`kottwitz-1986-base-change-unit-elements`), attaches to a witness
\(c\in A\) of his relations (A′), (B′) the identity \(N\delta = c\,\gamma\,c^{-1}\) in \(A\). In the
similitude setting the norm relation of the Library, `D.IsNormOf γ δ`, asks that
\(\nu(\gamma)=N_{L/F}(\nu(\delta))\) and that the matrices of \(b(\gamma)\) and \(N\delta\) be
conjugate in the linear group of the extended Hermitian space. This file shows that the
\(A\)-conjugacy produces exactly this relation, and records how the norm relation interacts with
stable conjugacy in \(G_F\). It plays the role that `conjugate_of_correspondsThrough` plays for
unitary groups in `Langlands.BaseChange.Unitary.FrobeniusUnitaryComparison`.

## Statements

Linear conjugacy over a product of fields (`UnramifiedUnitaryDatum`, coefficient product
\(M=\prod_w B_w\), linear group \(H=\prod_w \mathrm{GL}_n(B_w)\)):

- `exists_factor_of_single_ne_zero φ w hw`: a ring homomorphism \(\varphi:M\to K\) to a field with
  \(\varphi(e_w)\ne0\) for the idempotent \(e_w\) of the factor \(B_w\) factors as
  \(\varphi(y)=f(y_w)\) for a ring homomorphism \(f:B_w\to K\).
- `exists_index_single_ne_zero φ hφ w`: if a family \(\varphi_i:M\to K_i\) of ring homomorphisms to
  fields is jointly injective (\(\varphi_i(y)=0\) for all \(i\) forces \(y=0\)), some \(\varphi_i\)
  does not vanish on \(e_w\).
- `exists_conj_of_coefficientMaps φ hφ a b hab`: for such a family, if for every \(i\) the
  matrices \(\varphi_i(b)\) and \(\varphi_i(a)\) are intertwined by an invertible matrix over
  \(K_i\), then \(a\) and \(b\) are conjugate in \(H\).

Base and extended similitudes:

- `D.exists_conj_of_ambientExtend hh`: if the base changes of two linear units of the base space
  are conjugate in the extended linear group, they are conjugate in the base linear group.
- `D.isNormOf_of_isStablyConjugate hx hδ`: if \(x\) is stably conjugate to \(\gamma\) and
  \(x\) is a norm of \(\delta\) (`D.IsNormOf x δ`), then so is \(\gamma\).
- `D.isStablyConjugate_of_isNormOf hγ hx`: two base similitudes that are both norms of the same
  \(\delta\) are stably conjugate.

Completed coordinates:

- `similitudePairHom F n`: the similitude pair \(y\mapsto(y_1,\ y_2\,{}^{\tau}y_1^{-1})\) of a
  completed point, as a monoid homomorphism (`similitudePair_mul`, `similitudePair_one`).
- `P.coordFamily`: the completed coordinates \(\psi_r\) and the conjugate coordinates
  \(\psi_r\circ c\) of the extended coefficients; `P.coordFamily_faithful`: jointly injective.
- `P.multiplier_eq_and_exists_conj_of_conj hc`: if \(\Psi(g')=c\,\Psi(g)\,c^{-1}\) in \(A\) then
  \(g\) and \(g'\) have the same multiplier and their matrices are conjugate in the extended
  linear group.
- `P.isNormOf_of_conj hc`: if \(\Psi(N\delta)=c\,\Psi(b(x))\,c^{-1}\) in \(A\) then
  `D.IsNormOf x δ`.
- `P.isNormOf_of_correspondsThrough hc`: if \(c\) witnesses Kottwitz's relations for the images
  `P.baseEquiv x` and `P.upperEquiv δ` in the level `P.level` with twist `P.twist`, then
  `D.IsNormOf x δ`.

## Proof

For the product-of-fields statement, the idempotent \(e_w\) maps to an idempotent of a field, so
to \(0\) or \(1\); a nonzero image is \(1\), and then
\(\varphi(y)=\varphi(e_w y)=\varphi(e_w)\varphi(y)\) shows that \(\varphi\) only sees the
coordinate \(y_w\), giving \(f(b)=\varphi(\text{single}_w b)\). Joint injectivity applied to
\(e_w\ne0\) gives an index with \(\varphi_i(e_w)\ne0\). In the conjugacy statement, for every
factor \(w\) the hypothesis for that index says that \(b_w\) and \(a_w\), mapped by the field
embedding \(f:B_w\to K_i\), are intertwined over \(K_i\); since \(B_w\) has characteristic zero it
is infinite, and `Langlands.LinearAlgebra.exists_units_intertwiner_of_map` gives an invertible
\(W_w\) over \(B_w\) with \(b_wW_w=W_wa_w\). The family \((W_w)\) is a unit of \(\prod_w
M_n(B_w)\) that conjugates \(a\) to \(b\).

For base change, the family is \(y\mapsto(\iota(y))_w\) over the factors \(w\) of the extended
coefficients, where \(\iota\) = `D.coefficientExtend` is injective (a closed embedding); the
\(w\)-component of the given conjugator intertwines the \(w\)-components of the base-changed
matrices. Combining stable conjugacy and the norm relation is composition of conjugators,
using that `D.ambientExtend` is a homomorphism and that `D.baseChange` acts on matrices by
`D.ambientExtend` (`D.baseChange_matrixUnit`); for two norms of the same \(\delta\), the
conjugators combine into one between the base changes of \(\gamma\) and \(x\), which descends.

For the completed coordinates, the \(r\)-th entry of \(\Psi(g)\) is a pair of a matrix and a
multiplier, and `P.matrixPair_matrixUnit` identifies the images of the matrix of \(g\) under
\(\psi_r\) and \(\psi_r\circ c\) with the similitude pair of that entry. The relation
\(\Psi(g')c=c\,\Psi(g)\) is preserved by the monoid homomorphism `similitudePairHom`, and its two
matrix components give the intertwiners needed by `exists_conj_of_coefficientMaps` for the family
`P.coordFamily`, which is jointly injective by the field `P.eq_zero`. The multipliers live in the
commutative group \(\breve F^\times\), so they are unchanged by the conjugation; by
`P.groupMap_snd_val` and `P.scalar_eq_of_coord` the multipliers of \(g\) and \(g'\) agree. For
\(g=b(x)\) and \(g'=N\delta\), the multiplier of \(b(x)\) is the image of \(\nu(x)\) under
\(F\to L\), and `D.norm_multiplier` writes that of \(N\delta\) as the image of
\(N_{L/F}(\nu(\delta))\). The map \(F\to L\) is injective since \(L\) is nontrivial (it maps to
\(\breve F\) by \(\psi_0\)), so \(\nu(x)=N_{L/F}(\nu(\delta))\).

Finally, for a witness \(c\), the first statement of the Library's
`kottwitzFixedPointCorrespondence` gives \(\mathrm{norm}(\delta')=c\,\gamma'\,c^{-1}\) for the images
\(\gamma'\), \(\delta'\); `P.upperEquiv_norm`, `P.upperEquiv_val` and `P.baseEquiv_val` turn this into
\(\Psi(N\delta)=c\,\Psi(b(x))\,c^{-1}\), and `P.isNormOf_of_conj` concludes.
