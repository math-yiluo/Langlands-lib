# Expansion of joint compact data into joint transports

This module works over a finite family of archimedean fields `𝕜 i`, one for each place `i` of a finite index type `ι`, with blocks `π i` of a common block shape `B` in `GL_N`. It shows that a function on `∏_i GL_N(𝕜 i)` of a certain kind is a finite sum of joint transports of `K`-finite induced vectors. The joint transports `jointTransport s Θ` are those of the module `JointRealization`. The function must transform on the left like the induced representations, and on the joint unitary group its coefficients must be right-`K`-finite functions times Levi coefficients from compact-stable finite-dimensional subspaces.

The result is the archimedean step that writes a section as a finite sum of pure tensors of local sections. The motivation is the following, from Mœglin–Waldspurger 1989, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22. At the opening of §III.1, pp. 649–650, a finite set of places is chosen outside which the inducing data are unramified and the sections are spherical. On such sections the *normalized* global intertwining operator `N` acts through the product of the normalized local operators at the places of that set. The unnormalized operator `M` carries in addition the global normalizing factor: `M = r N` in the proof of Lemma III.1, p. 650 (the role of this factor is explained on p. 606). The induced representations are related to the restricted tensor product of local induced representations in the Appendix, p. 671, and that is the setting of finite sums of pure tensors. The compact picture of induced representations is in §II.1, pp. 643–644. The module is derived content: the statements and proofs here are not taken from that source. The proof averages over the compact Levi subgroup, which is the usual way to produce induced vectors with prescribed restrictions to the maximal compact subgroup.

Throughout, `unitaryCompact F n` is the unitary group in `GL_n(F)`, the compact Levi of one place is `∏_j unitaryCompact F (B.size j)`, and `compactLeviEmbedding F B` is its block-diagonal embedding into `unitaryCompact F N`. `LeviCoefficients π` is the tensor product `⊗_j (π_j)_K` of the `K`-finite vectors of the blocks. In this module it has the additive group built from its complex module structure (a local instance).

## Separation of variables over the places

These hold for groups `G i` with subsets `K i` (namespace `Langlands.NormalizedIntertwining.Archimedean`).

- `restrictPlaces K s k` (definition) is the point with the entries of `k` at the places of the finite set `s` and `1` elsewhere. `restrictPlaces_insert` describes it for `insert j s`.
- `placeProducts K A s` (definition) is the set of functions `k ↦ ∏_{i ∈ s} a_i(k_i)` on `∏_i K i` with `a_i` in a space `A i` of functions on `G i`.
- `mul_mem_span_placeProducts`: multiplying a function in the span of `placeProducts K A s` by a one-place function `a(k_j)` with `a ∈ A j` and `j ∉ s` gives a function in the span of `placeProducts K A (insert j s)`.
- `mem_span_placeProducts`: let `S` be a finite-dimensional space of functions on `∏_i G i` that is stable under right translation by `K j` at every place `j`. Suppose that for every `ξ ∈ S`, every place `j` and every point `z`, the one-place function `x ↦ ξ(z` with `z_j` replaced by `z_j x)` lies in `A j`. Then the restriction of every `ξ ∈ S` to `∏_i K i` lies in the span of `placeProducts K A univ`.

  The proof is by induction on the set of places. In the induction step, a basis of `S` and the Library's `exists_dual_eq_sum_eval` write each coordinate functional as a finite combination of point evaluations. The right translate of `ξ` at the new place `j` then expands in the basis, and its coefficients are one-place functions in `A j`.

## Compact averages at one place

Here `F` is one archimedean field and `π` is a family of blocks of shape `B`.

- `integrable_of_continuous_compact`: a continuous function on a compact Hausdorff space whose open sets are measurable is integrable for every finite measure.
- `continuous_compactLeviEmbedding'`: the embedding `compactLeviEmbedding F B` is continuous.
- `compactAction π` (definition) is the action of the compact Levi on `LeviCoefficients π`: the element `q` acts by `⊗_j (π_j).gkRep(q_j)`. It is a monoid homomorphism to the endomorphisms.
- `leviTensorMap_compactAction`: under the Library's `leviTensorMap π`, the action of `q` becomes right translation of the Levi argument by the block matrix of `q`.
- `leviTensorMap_mem_leviProduct`: `leviTensorMap π v` lies in the Library's space `leviProduct π`.
- `compactCoordinate hV b e e' q` (definition): for a subspace `V` stable under `compactAction π` and a basis `b` of `V`, these are the matrix coefficients of the action, so that `q · b_e = ∑_{e'} compactCoordinate hV b e e' q • b_{e'}` (`compactAction_basis`). They are multiplicative (`compactCoordinate_mul`) and, for finite-dimensional `V`, continuous in `q` (`continuous_compactCoordinate`).
- `compactAverage hV μ a b e e' k` (definition), for a measure `μ` on the compact Levi, a function `a` on `GL_N(F)` and a unitary `k`, is

  `∫ a(q⁻¹ k) · compactCoordinate hV b e e' q dμ(q)`,

  with `q` embedded by `compactLeviEmbedding F B`. So `∑_{e'} compactAverage hV μ a b e e' k • b_{e'}` is the average `∫ a(q⁻¹ k) (q · b_e) dμ(q)`. `continuous_compactAverage_integrand` says that the integrand is continuous when `a` is continuous.
- `compactAverage_compactLevi`: for a finite left-invariant measure `μ` and continuous `a`, the compact average is covariant: its value at `r k`, with `r` in the compact Levi, is `∑_{e''}` of its values at `k` times the matrix coefficients of `r`. The proof uses the left invariance of `μ` and `compactCoordinate_mul`.
- `exists_inducedKFinite_compactAverage`: let `κ` be a smooth compact Iwasawa factor (`LeviTensor.CompactFactor F N`), let `V` be finite-dimensional, let `μ` be finite and left-invariant, and let `a` be smooth and right-`K`-finite. Then for each basis vector `b_e` there is an induced vector `f` in `inducedKFinite π s` whose Levi tensor `leviTensorSlice s k f` at every unitary `k` is `∑_{e'} compactAverage hV μ a b e e' k • b_{e'}`.

  The proof first writes each compact average as a finite combination of left translates `k ↦ a(z k)`, by `exists_dual_eq_sum_eval` applied to the integral as a functional on the finite-dimensional span of the right translates of `a`. The function `k ↦ leviTensorMap π (∑_{e'} compactAverage … k • b_{e'})` is then a finite chart in the sense of the Library's `exists_inducedKFinite_of_finite_chart`, and it is covariant under the compact Levi by `compactAverage_compactLevi`. That theorem produces the induced vector, and `leviTensorMap_injective` identifies the Levi tensors.

## Separation of a joint compact datum into smooth one-place functions

- `smoothKFiniteFunctions F N` (definition) is the space of smooth functions on `GL_N(F)` that are right-`K`-finite under `unitaryCompact F N`.
- `exists_place_expansion`: let `c` be a function on `∏_i GL_N(𝕜 i)` that is smooth in each place separately, and whose right translates by the joint unitary group `∏_i unitaryCompact (𝕜 i) N` span a finite-dimensional space. Then there are finitely many coefficients `coef l` and functions `fa l i` in `smoothKFiniteFunctions (𝕜 i) N` such that `c(k) = ∑_l coef l · ∏_i fa l i (k_i)` for every point `k` of the joint unitary group. This is `mem_span_placeProducts` applied to the span of the right translates of `c`.

## Expansion of joint compact data into joint transports

- `tprod_sum_smul`: the pure tensor of the sums `∑_e y_i(e) • x_i(e)` is `∑_{e ∈ ∏_i κ i} (∏_i y_i(e_i)) • ⊗_i x_i(e_i)`.
- `tmul_basis_expansion`: for a basis `b` of `M`, every `X ∈ W ⊗ M` is `∑_e X_e ⊗ b_e`, where `X_e ∈ W` is the image of `X` under `id ⊗ b.coord e` followed by `W ⊗ ℂ ≅ W`.
- `exists_haar_probability`: a compact Hausdorff topological group with its Borel σ-algebra carries a left-invariant probability measure (the Haar measure normalized on the whole group).
- `integral_sum_mul_prod`: for σ-finite measures `μ i` and integrable `h x i`, the integral over the product measure `Measure.pi μ` of `∑_x C x · ∏_i h x i (q_i)` is `∑_x C x · ∏_i ∫ h x i dμ_i`. This is Fubini's theorem in the form `integral_fintype_prod_eq_prod`.
- `jointCompactAction q` (definition) is `⊗_i compactAction (π i) (q i)` on `⊗_i LeviCoefficients (π i)`, for an element `q` of the product of the compact Levis of the places.
- `IsJointRealization.compact_update` and `IsJointRealization.compact`: for a joint realization `Θ` (`IsJointRealization`), acting by `jointCompactAction q` on the coefficients is the same as translating the joint Levi argument on the right by the block matrices of `q`:

  `Θ((id ⊗ jointCompactAction q) X)(m) = Θ(X)(i ↦ m_i q_i)`.

  The first statement is the case of one place, from the compact law of the slot maps. The second follows by induction over the places and extensionality on pure tensors.
- `jointCompactAction_expansion`: for compact-stable subspaces `V i` with bases `bV i`, and `Y ∈ W ⊗ ⊗_i V i`, the value `Θ((id ⊗ jointCompactAction q)(Y))(m)`, with `Y` mapped into the joint coefficients, is

  `∑_e ∑_{e'} (∏_i compactCoordinate (hV i) (bV i) (e_i) (e'_i) (q_i)) · Θ(Y_e ⊗ ⊗_i bV i (e'_i))(m)`,

  where `Y_e ∈ W` is the coordinate of `Y` at the product basis vector `e` (Mathlib's `Basis.piTensorProduct`).

### The main theorem

`exists_jointTransport_expansion` takes:

- a joint realization `Θ` (`IsJointRealization Θ`), smooth compact Iwasawa factors `κ i` at every place, and parameters `s i`;
- finite-dimensional subspaces `V i ⊆ LeviCoefficients (π i)` stable under `compactAction (π i)`;
- finitely many functions `c a` on `∏_i GL_N(𝕜 i)`, each smooth in each place separately and with finite-dimensional span of right translates under the joint unitary group;
- linear maps `Λ a : Z → W ⊗ ⊗_i V i` on a complex vector space `Z`;
- functions `Φ u` on `∏_i GL_N(𝕜 i)` for `u ∈ Z`, and a set `U ⊆ Z`, such that, for all `u ∈ U`, all parabolic elements `p_i ∈ B.parabolic (𝕜 i)` and unitary `k_i`,

  `Φ u (i ↦ p_i k_i) = (∏_i inducingCharacter B (s i) (m_i)) · ∑_a c_a(k) · Θ(Λ a u)(m)`,

  where `m_i = B.leviProjection (𝕜 i) (p_i)` and `Λ a u` is mapped into the joint coefficients.

Its conclusion: there are `d`, linear maps `Λ' j : Z → W` and induced vectors `f j i ∈ inducedKFinite (π i) (s i)` for `j < d` such that, for every `u ∈ U` and every point `g`,

`Φ u g = ∑_j jointTransport s Θ (Λ' j u ⊗ ⊗_i f j i) g`.

The maps `Λ' j` and the vectors `f j i` are built from `Θ`, `κ`, `s`, the spaces `V i`, the functions `c a` and the maps `Λ a` only; they do not depend on `Φ` or `U`. The set `U` lets the hypothesis be required only for the parameters where `Φ u` is a well-defined function, for instance the values of a multilinear expression in local data.

The proof fixes a left-invariant probability measure `μ i` on the compact Levi of each place (`exists_haar_probability`). It expands each `c a` on the joint unitary group by `exists_place_expansion`, fixes bases `bV i` of the spaces `V i`, and takes the vectors `f` from `exists_inducedKFinite_compactAverage` applied to the one-place functions and basis vectors. The maps `Λ' j` are the coefficients `coef l` times the coordinates `u ↦ (Λ a u)_e`. At a point `g = p k`, every `q` in the product of the compact Levis gives another factorization `g = (p q)(q⁻¹ k)`. For this factorization the inducing characters are unchanged (`inducingCharacter_mul_unitary`), and the Levi argument is translated by `q`. `IsJointRealization.compact` and `jointCompactAction_expansion` turn this translation into the matrix coefficients of `q`. So `Φ u g` equals, for every `q`, a finite sum of constants times products over the places of functions of `q_i`. Integrating over `q` against `Measure.pi μ` and applying `integral_sum_mul_prod` gives a sum of products of compact averages. By `jointTransport_tmul_tprod_parabolic` and the defining property of the vectors `f`, this sum is the sum of the joint transports.
