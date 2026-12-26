# Proof of the transport of Arthur's unitary measures by Tits lifts

The module proves
`unitaryArthurMeasureTransport : UnitaryArthurMeasureTransportStatement.{u, v}`,
the statement `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasureTransportStatement`
of the module `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasureStatement`:
for a Weyl lift `x : Lift (std c) (std d)` of the quasi-split unitary group
`QuasiSplitUnitary.points F E b n` whose representative \(\tilde x\) has as matrix the type
`A` Tits matrix `ClassicalTits.matrix .linear E a`, and for pairs with
\(\tilde xQ\tilde x^{-1}=R\), \(\tilde xQ'\tilde x^{-1}=R'\), conjugation by \(\tilde x\)
carries `unitaryArthurMeasure F E b n μF Q Q'` to `unitaryArthurMeasure F E b n μF R R'`
(stated for lower integrals of functions `Φ`, `Φ'` with \(\Phi(y)=\Phi'(\tilde xy\tilde x^{-1})\)).

## Source

The measures are those of Arthur, *The Endoscopic Classification of Representations:
Orthogonal and Symplectic Groups* (2013), §2.3, p. 82, as encoded in `arthurMeasure`
(module `Langlands.Endoscopy.GenericIntertwining.ArthurMeasure`) and
`unitaryArthurMeasure` (module `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasure`).
The proof below is the change of variables behind the invariance of these measures under
Weyl conjugation, carried out for the root vectors
`rootVectors F E b n`: conjugation by a signed permutation matrix permutes the root
vectors up to sign and preserves their factors.

## Notation

`N` is `size b n`, `J` is `Shimura.KottwitzDual.signedAntidiagonal N E`, `σ` is
`conjugation F E`, \(j' = N-1-j\) is `Fin.rev j`, and `mat g` is the matrix of an element
`g` of a subgroup `G` of `GeneralLinear D L`.

## Proof

The module is organized in sections.

1. **Matrix algebra of the unitary group.** `unitary_relation`: every `g` in
   `points F E b n` satisfies \(\sigma(g)^{T}Jg=J\) (from `mem_groupOf_iff_conjTranspose`).
   `skew_conj`: if `T V = V T = 1` and both are unitary in this sense, then
   `T (skew A) V = skew (T A V)` for the projection `skew` of
   `UnitaryArthurMeasure.skew`. `skew_smul` pulls out a `σ`-fixed scalar.
   `antidiag_single`, `skew_single` and `skew_flip` compute
   \(J^{T}E_{lk}J = (-1)^{k+l}E_{l'k'}\) and show that the matrix units at `(k, l)` and
   at `(l', k')` give the same vectors under `skew` (with the coefficient
   \(-(-1)^{k+l}\sigma(c)\)). `traceZero_spec`: `traceZero F E` is nonzero with
   \(\sigma(\delta)=-\delta\).
2. **Type `A` Tits matrices.** `titsA K a` is `ClassicalTits.matrix .linear K a` indexed by
   `Fin N`; its column `j` has the single nonzero entry `titsCoeff K a j`
   \(=(-1)^{\mathrm{crossings}(a,j)}\) (`titsCoeff_eq`) in row `titsRow a j`. The row map is
   injective when `titsA K a` has a left inverse (`titsRow_injective`), and
   `titsA_conj_single` computes
   \(T E_{kl}(c) T^{-1} = (s_k s_l)\,E_{r(k)\,r(l)}(c)\) with \(r\) the row map and
   \(s_j\) the signs.
3. **The permutation of root positions.** `titsRow_rev`: if `titsA E a` is unitary, its row
   map commutes with \(j\mapsto j'\) (compare the entries at \((j, j')\) of the unitary
   relation). `posPair r (k, l)` is `(r k, r l)` when \(r(k)+r(l)+1\le N\) and
   \((r(l)', r(k)')\) otherwise, the position in `roots b n` of the same root space.
   It maps `roots b n` to itself (`posPair_mem`), is injective there (`posPair_injOn`,
   using `posPair_mixed`), and preserves the antidiagonal condition `k + l + 1 = N`
   (`posPair_antidiag`); `rootPerm` is the resulting permutation of `roots b n`.
   `conj_rootVector`: conjugation by a unitary type `A` Tits matrix carries
   `rootVector F E b n q e` to \((-1)^m\) times `rootVector F E b n (posPair r q) e` for
   some `m`, by `skew_conj`, `titsA_conj_single`, `skew_smul` (signs are `σ`-fixed,
   `sign_conj`) and, when the position has to be flipped, `skew_flip` with `flip_coeff`
   (which uses \(\sigma(\delta)=-\delta\)).
4. **Conjugation, root groups and the coset map.** For `x` in `G` and subgroups with
   \(g\in H \iff xgx^{-1}\in H'\): `matrixIn_conj` transports `MatrixIn`,
   `expMat_conj` gives \(\exp(TAV)=T\exp(A)V\) when \(TV=VT=1\), and
   `forall_matrixIn_iff` shows that the root group of `X` lies in `H` if and only if the
   root group of `Y` lies in `H'` when \(xXx^{-1}=\pm Y\) (the sign is absorbed by
   \(t\mapsto -t\)). Hence `mem_movingRoots_iff`: a permutation `e` of the indices with
   \(xX_ix^{-1}=\pm X_{e(i)}\) maps `movingRoots F X N N'` onto `movingRoots F X R R'`.
   `cosetOf_eq` and `cosetOf_of_not` evaluate `cosetOf`.
5. **Measurability of the coset map.** `isClosedEmbedding_mat`: if `G` is closed in
   `GL_D(L)` and inversion on `G` is the restriction of a continuous map `inv'` of
   matrices, the matrices of a closed subgroup `N'` of `G` form a closed embedding (the
   map \(A\mapsto (A, \mathrm{inv}'(A))\) identifies it with the closed embedding
   `Units.embedProduct`). So `cosetOf` is `Function.extend` of the quotient map along a
   measurable embedding and is Borel measurable (`measurable_cosetOf`), and
   `measurable_arthurCoset` shows that \(t\mapsto (N\cap N')\exp(\sum_q t_qX_q)\) is
   measurable when `algebraMap F L` is continuous and `F` is second countable. This
   measurability is what `Measure.map_map` needs in step 7.
6. **The unitary group.** `continuous_algebraMap_carrier` (by `IsModuleTopology` over
   \(\mathbb Q_p\)), `mat_inv_eq` (\(g^{-1}=J^{T}\sigma(g)^{T}J\)) and
   `continuous_unitaryInv` supply the hypotheses of step 5, with
   `QuasiSplitUnitary.isClosed_points` and the field `LeviParabolic.closed`.
   `cosetOf_conj`: the homeomorphism
   `Plancherel.StandardIntertwining.ambientEquivQuotient` of conjugation by `x` maps
   `cosetOf A` for `(N, N')` to `cosetOf (x A x⁻¹)` for `(R, R')`. `conj_rootVectors`
   packages step 3: a permutation `e = rootPerm × id` of `roots b n × Bool` preserving
   `factors F E b n`, with \(xX_ix^{-1}=(-1)^{m_i}X_{e(i)}\) as `F`-scalars.
   `measurePreserving_mul_neg_one_pow`: \(c\mapsto c(-1)^m\) preserves an additive Haar
   measure (by `Measure.measurePreserving_neg`).
7. **The theorem.** Let `φ` be `ambientEquivQuotient` for conjugation by \(\tilde x\)
   (its radical hypotheses come from `Lift.Transports.radical`), so that
   \(\Phi=\Phi'\circ\varphi\) by `Quotient.ind` and the hypothesis on `Φ`, `Φ'`. Let
   `e` come from `conj_rootVectors`; `mem_movingRoots_iff` makes `e` a bijection `eQR`
   between the moving roots of `(Q, Q')` and of `(R, R')`. Let
   \(\Psi(t) = \big(t_q(-1)^{m_q}\big)\) reindexed along `eQR`
   (`MeasurableEquiv.piCongrLeft`); it preserves the product of copies of `μF`
   (`measurePreserving_pi`, `measurePreserving_piCongrLeft`). Then
   \(\varphi\circ f_Q = f_R\circ\Psi\) for the coset maps \(f_Q, f_R\), by `cosetOf_conj`,
   `expMat_conj` and reindexing the sum along `eQR`. By `Measure.map_smul`,
   `Measure.map_map` (with the measurability of step 5) and `Finset.prod_equiv` (the
   factors are preserved), `Measure.map φ` of the measure of `(Q, Q')` is the measure of
   `(R, R')`. Finally `lintegral_map_equiv` along `φ.toMeasurableEquiv` gives the
   equality of the lower integrals.

The membership hypotheses `Q, Q' ∈ parabolicsWithLevi …` of the statement are not used.
The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
