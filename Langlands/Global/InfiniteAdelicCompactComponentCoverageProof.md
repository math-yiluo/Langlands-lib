# Maximal compact subgroups meet every connected component of `G(F_∞)`: proof

The theorem `Langlands.Global.infiniteAdelicCompactComponentCoverage` proves
`Langlands.Global.InfiniteAdelicCompactComponentCoverageStatement`: for a connected
reductive group `G` over a number field `F`, every maximal compact subgroup `K` of the
archimedean point group `G(F_∞)` meets every connected component of `G(F_∞)`, that is,
every `g` in `G(F_∞)` lies in `connectedComponent k` for some `k ∈ K`.

The module proves three results, from a group with a matrix realization, to one
infinite place, to the product over all infinite places.

## Matrix groups closed under adjoints

`Langlands.CompactIwasawa.IsMaximalCompact.exists_mem_connectedComponent_of_polynomialStar`
concerns a group `X` whose multiplication is separately continuous, together with a
group homomorphism `ρ : X → GL_d(𝕜)`, `𝕜` either `ℝ` or `ℂ` (an `RCLike` field), that is
a closed embedding and whose image is polynomially defined
(`Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined`) and closed under the
conjugate transpose. It shows that every maximal compact subgroup `K` of `X` meets
every connected component of `X`. Let `U` be the inverse image under `ρ` of the unitary
group, `Langlands.Group.MatrixPolarCompact.unitarySubgroup ρ`.

1. *`K` is conjugate to `U`.* The image of `K` is a compact subgroup of the image of
   `ρ`, so `Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary` gives a
   point `a` of `X` with `a⁻¹ K a` mapped into the unitary group, that is
   `a⁻¹ K a ≤ U`. Conjugation by `a⁻¹` is a multiplicative homeomorphism, so `a⁻¹ K a`
   is maximal compact (`IsMaximalCompact.map`); `U` is compact
   (`Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup`), hence
   `a⁻¹ K a = U`. This step is the argument of the private lemma of the module
   `Langlands.Global.InfinitePlaceMaximalCompactConjugacy`, repeated here as a private
   lemma.
2. *Polar factors.* For `g` in `X`,
   `Langlands.Group.InternalPolarFactors.exists_unitary_posDef_factors_of_range` writes
   `a⁻¹ g a = k₀ p` with `k₀ ∈ U` and `ρ p` positive definite.
3. *A path from `1` to `p`.* By `Langlands.Group.AlgebraicPolar.positivePower_mem`, the
   real powers `positivePower (ρ p) _ t`, `t ∈ ℝ`, lie in the image of `ρ`; they depend
   continuously on `t` (`Langlands.Group.AlgebraicPolar.continuous_positivePower`) and
   equal `1` at `t = 0` and `ρ p` at `t = 1` (`positivePower_zero`, `positivePower_one`).
   Since `ρ` is an embedding, their inverse images form a continuous map `h : ℝ → X`
   with `h 0 = 1` and `h 1 = p`.
4. *Conclusion.* Write `k₀ = a⁻¹ k a` with `k ∈ K`. The continuous map
   `t ↦ a (k₀ h(t)) a⁻¹` takes the value `k` at `t = 0` and `g` at `t = 1`. Its range is
   connected, because `ℝ` is, so `g ∈ connectedComponent k`.

## One infinite place

`Langlands.Global.InfinitePlaceGroupPoints.exists_mem_connectedComponent_of_isMaximalCompact`
proves the statement for the point group `G(F_v)` of a connected reductive group `G` at
one infinite place `v`, with the topology `InfinitePlaceGroupPoints.topologicalSpace`.
The set-up is the one of
`Langlands.Global.InfinitePlaceGroupPoints.infinitePlaceMaximalCompactConjugacy`: the
base change `completionBaseChange F G v` is connected reductive over the completion
`F_v`, which is `ℝ` or `ℂ` as an `RCLike` field;
`Langlands.GroupScheme.SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement`
gives a matrix representation of the base change into `GL_d` over `F_v` that is a closed
immersion and whose image on `F_v`-points is closed under the conjugate transpose. Its
map on `F_v`-points, composed with the multiplicative homeomorphism
`completionBaseChangeHomeomorph F G v`, is a closed embedding of `G(F_v)` into
`GL_d(F_v)` (`Langlands.GroupScheme.MatrixRepresentation.isClosedEmbedding_affineMatrix`)
with polynomially defined image
(`Langlands.GroupScheme.MatrixRepresentation.affineMatrix_range_isPolynomiallyDefined`).
The first result then applies.

## All infinite places

`Langlands.Global.infiniteAdelicCompactComponentCoverage` proves the statement. A
connected reductive group is affine, so the multiplicative homeomorphism
`InfiniteAdelicGroupPoints.completions F G` identifies `G(F_∞)` with the product of the
groups `G(F_v)` over the infinite places `v`. It carries `K` to a maximal compact subgroup
`H` of the product (`IsMaximalCompact.map`), whose image in each factor is maximal
compact (`IsMaximalCompact.map_eval`) and which is the product of these images
(`IsMaximalCompact.eq_pi_map_eval`). At each place `v` choose `k_v` in the image of `H`
with `g_v` in `connectedComponent k_v`. The family `(k_v)` lies in `H`, so it is the image
of some `k ∈ K`. The product of the components `connectedComponent k_v` is preconnected
(`isPreconnected_univ_pi`) and contains `(k_v)` and `(g_v)`, so the image of `g` lies in
the connected component of the image of `k`; applying the inverse homeomorphism gives
`g ∈ connectedComponent k`.

## Correspondence with the sources

Borel, *Lie Groups and Linear Algebraic Groups, I. Complex and Real Groups* (lecture
notes, 2000–2001), §6.3, printed pp. 42–43 (PDF page = printed page), proves for an
algebraic self-adjoint subgroup `H` of `GL_n(ℝ)` that `H = K · exp 𝔭` with
`K = H ∩ O(n)`: in the polar decomposition `g = k · p` of an element of `H`, the
powers `p^{2m}` lie in `H`, and a lemma on polynomials vanishing on `e^{mX}`, `m ∈ ℤ`,
puts the whole one-parameter group `exp(ℝ X)` with `p² = exp X` in `H`, so `k` and `p`
lie in `H`. Steps 2 and 3 above follow this argument with real powers of a positive
definite matrix in place of `exp(ℝ X)`; `positivePower_mem` is the analogue of the lemma
on `e^{mX}`, and the path `t ↦ p^t` is the connectedness of `P = exp 𝔭`. Wallach, *Real
Reductive Groups I* (1988), Lemma 2.1.5, printed p. 44 (PDF p. 64), gives the same
decomposition `K₀ × 𝔭 → G₀`, `(k, X) ↦ k exp X`, for real self-adjoint groups.
Borel §6.7, printed p. 47, states that the maximal compact subgroups of a real reductive
group are conjugate under the identity component and that `G = K · P`; the conclusion
then holds for every maximal compact subgroup. Step 1 above instead obtains the
conjugacy of `K` to the unitary subgroup from
`Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary`, by a point of the
group that need not lie in the identity component; conjugation by that point carries
the path of step 4 into the group, so the identity component is not needed. Complex
places need no separate treatment: the matrix argument covers `𝕜 = ℂ`.

Registered sources: `borel-lie-groups-linear-algebraic-groups-2000`, SHA-256
`784f2fc696cc43c5e4375b8d1414439cce180a7273caa620aa27a9c4d8d1809c`;
`wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
