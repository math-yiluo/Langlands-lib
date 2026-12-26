# Monomial bounded parameters of even special orthogonal groups

`Langlands.Endoscopy.Real.TemperedParameter.Even` constructs bounded L-parameters of the real quasi-split even special orthogonal groups `StandardClassical.evenSO m δ r hr` of rank $m+1$ from monomial data. It assembles such data from the blocks of a tempered parameter attached to a cuspidal Levi subgroup $GL_1(\mathbb R)^a\times GL_2(\mathbb R)^c\times G_-$. Here $G_-$ is an even special orthogonal group of rank $r$ and the same discriminant, and $n = r + a + 2c$. The output is `EvenData.parameter D h : StandardParameter (evenStandard m η)` (`StandardParameter` and `evenStandard` are in `Langlands.Endoscopy.Real.TemperedParameter.Family`). This is the even orthogonal counterpart of `Langlands.Endoscopy.Real.TemperedParameter.Block`, and it reuses that module's `GLDatum` blocks and `UnitChar` characters.

The conventions are those of AGIKMS, arXiv:2410.13504v3, §1.1 p. 16 and §1.5 pp. 19–20. For $n=m+1$ the standard orthogonal image has degree $2n$ and determinant $\eta$. The Weil image is bounded and the last $SL_2$ is trivial. The construction gives a representative. Sections correspond bijectively to orthogonal homomorphisms with prescribed determinant before taking conjugacy classes. The map from special orthogonal parameter classes to full orthogonal classes can identify two classes, as on p. 20.

## The standard orthogonal image in split coordinates (`EvenMonomial`)

The dual group of $SO_{2(m+1)}^\eta$ is `EvenOrthogonal.dual m`, the complex special orthogonal subgroup of `EvenOrthogonal.full m 1`. The latter realizes $O_{2(m+1)}(\mathbb C)$, contains the standard images of sections and acts by conjugation in the full orthogonal convention. It is the isometry group of the form `pairing m 1` on `Space m ℂ = Index m → ℂ`, with `Index m = Half m ⊕ Half m` and `Half m = Option (Fin m)`. The form is a sum of $m$ hyperbolic planes and the middle plane $\langle 2,-2\rangle$ on the coordinates `none`. Monomial matrices preserving a split form are easier to handle, so the module changes coordinates.

- `monoMap σ d` is the linear automorphism $e_k\mapsto d_k e_{\sigma k}$ of `κ → ℂ`. `monoMap_apply` evaluates it. `monoMap_mul` composes two such maps. `monoMap_one_eq` identifies the diagonal case with a diagonal matrix. `det_monoMap` computes the determinant $\operatorname{sgn}(\sigma)\prod_k d_k$ from a factorization into a permutation matrix and a diagonal matrix.
- `isSemisimple_diagonal`: a diagonal matrix is semisimple, including when entries repeat. It is annihilated by the separable polynomial $\prod_{c}(X-c)$ over its distinct entries.
- `splitForm a b` is $\sum_k a_k b_{\bar k}$ on `κ ⊕ κ`, where $\bar k$ is `k.swap`, so `inl i` is paired with `inr i`. By `splitForm_monoMap`, a monomial map preserves it when $\sigma$ commutes with the exchange and $d_k d_{\bar k} = 1$.
- `splitCoord`, `unsplitCoord` and the linear equivalence `toSplit m` replace the middle-plane coordinates $(x,y)$ by $(x+y, x-y)$, the coordinates on its two isotropic lines, and leave the hyperbolic coordinates alone. `pairing_eq` shows that `pairing m 1` becomes `splitForm` on `Half m ⊕ Half m`, because $(x+y)(x'-y') + (x-y)(x'+y') = 2xx' - 2yy'$.
- `glEquiv m` takes matrices in the basis `orthogonalBasis m` on all linear automorphisms of `Space m ℂ`. On the orthogonal group it is the Library's `orthogonalGL m` (`orthogonalGL_eq`, by definition). `glEquiv_equivFun` and `glEquiv_apply` give its action and entries. `isSemisimple_glEquiv` transports semisimplicity, and `continuous_glEquiv` gives continuity of a family of matrices from pointwise continuity of the automorphisms and their inverses.

## Monomial data (`EvenDatum`)

`EvenDatum ι` describes a monomial representation of $W_{\mathbb R}$ in the split coordinates indexed by `ι ⊕ ι`. It has continuous characters `χ k` of $\mathbb C^\times$ on the coordinate lines, a permutation `σ` and scalars `d k`, so that $j$ acts by $e_k\mapsto d_k e_{\sigma k}$. The conditions are:

- `swap`: $\sigma$ commutes with the exchange $k\mapsto\bar k$;
- `dual`: $\chi_{\bar k} = \chi_k^{-1}$;
- `conj`: $\chi_{\sigma k}(\bar z) = \chi_k(z)$;
- `invol`: $\sigma$ is an involution;
- `sq`: $d_{\sigma k} d_k = \chi_k(-1)$, so the image of $j$ squares to the image of $-1$;
- `form`: $d_k d_{\bar k} = 1$;
- `unit`: the characters have norm one.

The constructions on such a datum `D` are:

- `D.complex` is $z\mapsto\operatorname{diag}(\chi_k(z))$, `D.jMap` is the monomial image of $j$, and `D.coord` is their extension to $W_{\mathbb R}$ by `weilLift`. `jMap_conj` and `jMap_sq` are the two relations `weilLift` needs. `coord_apply` and `coord_ofComplex` evaluate the result. `splitForm_coord` shows that `D.coord` preserves `splitForm`, from `dual`, `swap` and `form`.
- `D.jDet` $=\operatorname{sgn}(\sigma)\prod_k d_k$. By `prod_χ` the characters multiply to $1$, so `det_coord` gives determinant $1$ on $\mathbb C^\times$ and `jDet` on $j$.
- For `ι = Half m`, `D.orthoMap` conjugates `D.coord` back by `toSplit m`. `orthoMap_mem` shows that it lands in `full m 1` (via `pairing_eq`), and `D.orthoFull` is the resulting homomorphism to $O_{2(m+1)}(\mathbb C)$. `det_orthoFull` computes its determinant. By `det_eq`, if `D.jDet` equals the value at $j$ of `realDiscriminant δ r hr`, the determinant character equals `realDiscriminant δ r hr` on all of $W_{\mathbb R}$, because it is trivial on $\mathbb C^\times$ (`realDiscriminant_ofComplex`).
- `sectionOfImage` inverts the equivalence `OrthogonalSection m χ ≃ OrthogonalImage m χ` asserted in `OrthogonalSectionStatement` and proved as `orthogonalSection` (module `Langlands.Endoscopy.Real.OrthogonalSectionProof`). The equivalence matches sections of the L-group with orthogonal representations of determinant `χ`. `toFull_sectionOfImage` records that the section has the prescribed orthogonal image.
- `D.toGL` is the standard image in $GL_{2(m+1)}(\mathbb C)$. `isL` checks the conditions of `IsL`:
  - semisimplicity on $\mathbb C^\times$: the image is conjugate to a diagonal matrix;
  - continuity, from continuity of the characters and of `toSplit m`;
  - the condition `AlgebraicL`, by constant polynomials.

  `bounded` places the image of $\mathbb C^\times$ in the continuous image of the compact torus `Half m ⊕ Half m → Circle`.
- With `hdet : D.jDet = realDiscriminant δ r hr j`, `D.toSection hdet` is the section of the L-group of `StandardClassical.evenSO m δ r hr`. `image_toSection` shows that its standard image is `D.toGL`, and `D.toParameter hdet` is the bounded parameter.

## Blocks

- `cross k hk` is the block $\operatorname{Ind}_{W_{\mathbb C}}^{W_{\mathbb R}}(z/|z|)^k$ for even $k$, on `Unit ⊕ Unit`. It has the characters $(z/|z|)^{\pm k}$ on the two lines, exchanged by $j$ with scalars $1$. The relation `sq` needs $(-1)^k = 1$, which is why $k$ must be even: for even $k$ the induced representation is orthogonal. Its determinant on $j$ is $-1$ (`jDet_cross`, using `sign_sumComm_unit`).
- `ofGL E` puts a `GLDatum` block $\psi_E$ on the first half and its dual $\psi_E^\vee$ on the second half: characters $\psi_i^{-1}$, the same involution, and scalars $f_i^{-1}$. This realizes $\psi_E\oplus\psi_E^\vee$, the image of the Levi subgroup $GL_s(\mathbb C)$ of $SO_{2s}(\mathbb C)$. Its determinant on $j$ is $1$ (`jDet_ofGL`).
- `append D E` is the orthogonal direct sum on `ι ⊕ κ`. It is regrouped through `appendEquiv` into `(ι ⊕ ι) ⊕ (κ ⊕ κ)`, with permutation `appendPerm` (`appendEquiv_appendPerm`, `appendEquiv_swap`). `jDet_append` shows that `jDet` is multiplicative.
- `family D` is the orthogonal direct sum of a finite family of data on `α × β`. It is regrouped through `familyEquiv` into `α × (β ⊕ β)`, with permutation `familyPerm` (`familyEquiv_familyPerm`, `familyEquiv_swap`). `jDet_family` gives the product of the `jDet`.
- `reindex e D` transports a datum along a bijection `e : κ ≃ ι` applied to both halves (`sumCongr_swap`). `jDet_reindex` shows that `jDet` is unchanged.

All conditions are checked on the summands after the regrouping (`apply_permCongr`). The signs come from `Equiv.Perm.sign_permCongr`, `Equiv.Perm.sign_sumCongr` and `Equiv.Perm.sign_prodCongrRight`.

## Block data and the parameter

`EvenData η` describes a tempered parameter of $SO_{2n}^\eta$, the group `evenStandard (n-1) η`, whose discriminant `evenSign η` is $-1$ exactly when `η` holds. It collects:

- the numbers `lines`, `planes` and `residualRank` of blocks;
- the signs and imaginary exponents `line` of the `GL_1` blocks (`GLDatum.line`);
- the weights and imaginary exponents `plane` of the `GL_2` blocks (`GLDatum.plane`);
- the even residual weights `weight`;
- the condition `parity`: $(-1)^r$ is $-1$ exactly when `η` holds.

The determinant of the image of $j$ must be the value at $j$ of `realDiscriminant`, which is $1$ or $-1$ according to the sign of the discriminant (`realDiscriminant_j`). The `GL` blocks contribute $1$ and each residual block contributes $-1$, which forces the condition `parity`. For a group of rank $r$ and discriminant $d$, the inequality $(-1)^r d > 0$ is also the conclusion of the conditional corollary `RealDiscreteDiscriminantStatement.sign` for parameters with finite centralizer.

- `EvenData.rank` is $r + a + 2c$. `Coord` is the index set `((Fin r × Unit) ⊕ (Fin a × Fin 1)) ⊕ (Fin c × Fin 2)`, and `card_coord` computes its size.
- `EvenData.datum` is the direct sum of the residual blocks `cross (weight i)`, then the `ofGL` of the `GL_1` blocks, then the `ofGL` of the `GL_2` blocks. `jDet_datum` computes its determinant on $j$ as $(-1)^r$, and `jDet_reindex_datum` matches this with the discriminant.
- For `h : D.rank = m + 1`, `EvenData.parameter D h` transports `datum` to `Half m` along a bijection obtained from `Fintype.equivOfCardEq`. It is then the parameter `toParameter` of the result. Its image is $\bigoplus_{\text{lines}}(\chi\oplus\chi^{-1})\oplus\bigoplus_{\text{planes}}(\operatorname{Ind}\oplus\operatorname{Ind}^\vee)\oplus\bigoplus_i\operatorname{Ind}(z/|z|)^{k_i}$.

When $k_i = 2\lambda_i$ for the Harish-Chandra parameter $\lambda$ of a discrete series or limit of discrete series of $G_-$ in standard coordinates, the last sum is the parameter that the archimedean local Langlands correspondence attaches to it. For $\lambda_i = 0$ the block is $\operatorname{Ind}(1) = 1\oplus\operatorname{sgn}$. This file does not formalize that correspondence.

The module does not prove that the class of the parameter is independent of the chosen bijection or of the order of the blocks.
