# Stable class measures at regular points of a product of unitary groups: proof

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistenceProof`.

The theorem `Langlands.RealReductive.unitaryRegularStableClassMeasures` proves
`Langlands.RealReductive.UnitaryRegularStableClassMeasuresStatement ι n p` for every finite index
type `ι` (`[Fintype ι]`), every `n : ℕ` and every `p : ι → ℕ`; its type has exactly the binders
`(ι : Type u_1) [Fintype ι] (n : ℕ) (p : ι → ℕ)` of the statement. The statement takes no
`DecidableEq ι` instance, so the result holds in particular for every `ι` with decidable equality;
the proof chooses decidable equality on `ι` classically where the auxiliary lemmas use it. The
statement is in the
module `Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistence`: for every Haar
measure `μG` on `G = productUnitaryGroup ι n p`, every `c > 0` and every regular point `γ` of `G`,
the type `StableClassMeasures ι n p μG γ c` is nonempty. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

Throughout, `A = ι → M_n(ℂ)` (`ProductMatrices ι n`) and `σ_p` is the product of the signature
adjoints `signatureAdjoint n (p i)`, so that `G = {g ∈ Aˣ | g σ_p(g) = 1}`.

The proof follows the two claims explained on the page of the statement: finiteness of the
conjugacy classes in a regular stable class, and normalized measures on the centralizers. It is
assembled from these results of the Library.

- `Langlands.Shimura.exists_signatureUnitary_classCode` (module
  `Langlands.Shimura.Unitary.SignatureUnitaryClassCode`): for a semisimple `g ∈ GL_n(ℂ)` that is
  a similitude of multiplier `c` for the signature form (`g s(g) = c` for the signature adjoint
  `s`), a code with values in `Fin n → Bool` on the similitudes of multiplier `c` that are
  conjugate to `g` in `GL_n(ℂ)`, such that two of them with the same code are conjugate by an
  element of the unitary group of the signature form.
- `Langlands.Shimura.productMatrixTraceForm_nondegenerate_skewCommutant` and
  `Langlands.Shimura.productMatrixTraceForm_units_conj` (module
  `Langlands.Shimura.Unitary.SignatureProductTraceForm`): the trace form
  `(X, Y) ↦ ∑_i Re tr(X_i Y_i)` is nondegenerate on the `σ_p`-skew elements commuting with a
  similitude whose factors are semisimple, and it is invariant under conjugation by units.
- From the module `Langlands.Representation.RealReductive.UnitaryCartan.LieStructure`: the
  exponential Lie algebra `isExpLieAlgebra_unitaryLie` of `G`, the closedness of centralizers
  `isClosed_pointCentralizer`, local compactness and second countability of `G` and of its
  centralizers, and `isMulRightInvariant_of_isHaarMeasure` (every Haar measure on `G` is right
  invariant).
- `Langlands.LinearLieGroup.IsExpLieAlgebra.exists_normalizedInvariantHaar` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar`): a closed matrix group with an
  exponential Lie algebra `V`, and a nondegenerate bilinear form on `V` invariant under the adjoint
  action, carries a left and right invariant Haar measure of exponential density one for that
  form; `HasExponentialDensity.nnreal_smul` and `HasExponentialDensity.tendsto_basis` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.NormalizedExponentialDensity`) rescale the density
  and compute it on coordinate boxes.
- `Langlands.LinearLieGroup.rangeHomeomorph` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroupImmersion`): a closed embedding of
  topological groups is an isomorphism of topological groups onto its image.
- `Langlands.QuotientIntegration.compatibleMeasureExists` (module
  `Langlands.Analysis.Local.QuotientMeasureExistence`): let `H` be a closed subgroup of a Hausdorff
  locally compact topological group `G`, with Borel measurable structures on `G`, `H` and
  `LeftQuotient H`, and with regular Haar measures on `G` and on `H` that are also right
  invariant (two-sided invariant). Then a measure on `LeftQuotient H` satisfying `IsCompatible`
  exists. Here `LeftQuotient H` is the space `H \ G` of cosets `H g` (the quotient by
  `QuotientGroup.rightRel H`), not Mathlib's `G ⧸ H` of cosets `g H`. A compatible measure `ν` is
  nonzero, regular and invariant under right translation by `G` on `H \ G`, and satisfies the
  Weil formula `∫_{H \ G} (∫_H f(h g) dμ_H) dν = ∫_G f dμ_G` (with the inner average integrable)
  for every compactly supported continuous `f : G → ℂ`.

## Finitely many conjugacy classes

`exists_regular_stableClass_representatives` proves: for a regular point `γ` there are `m` and
`g_0, …, g_{m-1}` in `G`, each stably conjugate to `γ`, pairwise not conjugate in `G`, and such
that every point stably conjugate to `γ` is conjugate in `G` to some `g_j`.

1. `isSemisimple_toLin'_of_nodup`: a complex matrix whose characteristic polynomial has distinct
   roots is semisimple, since that polynomial is then squarefree and annihilates the matrix
   (Cayley–Hamilton). So every factor `γ_i` of a regular point is semisimple.
2. `factorUnitHom i : Aˣ →* GL_n(ℂ)` takes the factor `i`; `factorUnit_mul_signatureAdjoint`
   says every factor of a point of `G` is unitary for its signature form, that is, a similitude of
   multiplier one.
3. Let `S` be the set of points of `G` stably conjugate to `γ`. For `δ ∈ S` and each `i`, the
   factor `δ_i` is conjugate in `GL_n(ℂ)` to `γ_i` (image of the conjugacy of `γ` and `δ` in `Aˣ`
   under `factorUnitHom i`). The class code of `exists_signatureUnitary_classCode` for `γ_i` and
   multiplier one therefore gives a map `b_i : S → (Fin n → Bool)` such that `b_i(x) = b_i(y)`
   implies that `x_i` and `y_i` are conjugate by the unitary group of the factor `i`.
4. `isConj_of_factorwise`: if for every `i` the factors `x_i` and `y_i` are conjugate by an
   element `k_i` of the unitary group of the factor `i`, then `(k_i)_i` is a point of `G`
   conjugating `x` to `y`.
5. The combined code `c(x) = (b_i(x))_i` takes values in the finite type `ι → Fin n → Bool`. For
   each value `v` in its range choose `a(v) ∈ S` with code `v`. By steps 3 and 4 every `x ∈ S` is
   conjugate in `G` to `a(c(x))`, so the map `v ↦ [a(v)]` from the range of `c` to the quotient of
   `S` by conjugacy in `G` is surjective, and this quotient is finite. Enumerating it by
   `Fin m` and choosing a representative of each class gives the `g_j`: they are pairwise not
   conjugate because distinct classes are disjoint, and every point of `S` lies in one of the
   classes.

## Normalized measures on the centralizers

All topologies on `A` are the product topology; the module `LieStructure` provides the normed
algebra structure on `A` used for the exponential.

1. `mem_centralizerLie_iff_mem_unitaryLie` and `centralizerLie_eq_skewCommutant`: `X` lies in
   `centralizerLie ι n p D` exactly when `σ_p(X) = -X` and `XD = DX`; that is, `centralizerLie` is
   the skew-adjoint commutant `skewCommutant` of `D` for the product involution.
2. `centralizerUnitHom ι n p δ` is the inclusion of the centralizer `pointCentralizer ι n p δ`
   into `Aˣ`, and `isClosedEmbedding_centralizerUnitHom` says it is a closed embedding (the
   centralizer is closed in `G`, which is closed in `Aˣ`).
3. `isExpLieAlgebra_centralizerRange`: the image of the centralizer of `δ` in `Aˣ` has the
   exponential Lie algebra `centralizerLie ι n p δ`. The exponential of an `X` in
   `centralizerLie` lies in `G` (exponential Lie algebra of `G`) and commutes with `δ`, so it lies
   in the centralizer. For the local converse, take the neighbourhood of zero of the exponential
   Lie algebra of `G`, intersected with the set of `X` such that `δ⁻¹Xδ` lies in the source of the
   local inverse of the exponential. If `exp X` lies in the centralizer, then `X` lies in the Lie
   algebra of `G`, and `exp(δ⁻¹Xδ) = δ⁻¹ exp(X) δ = exp X`; injectivity of the exponential on that
   source gives `δ⁻¹Xδ = X`, so `X` commutes with `δ`.
4. `exists_hasTraceDensity_of_isExpLieAlgebra`: let `J ⊆ Aˣ` have exponential Lie algebra `V`, on
   which the trace form is nondegenerate, and let `H` be a topological group isomorphic to `J`.
   Then for every `c > 0`, `H` carries a left and right invariant Haar measure `μ` with
   `HasTraceDensity ι n μ (x ↦ φ(x)) V c`. The trace form restricted to `V` is invariant under the
   adjoint action of `J` (conjugation invariance of the trace), so
   `exists_normalizedInvariantHaar` gives a two-sided Haar measure `η` on `J` of exponential
   density one for it. The measure `c • η` has exponential density `c`, and its image under the
   inverse isomorphism `J ≃ H` is a two-sided Haar measure on `H`. For a basis `b` of `V`, the
   Gram matrix of the restricted trace form in `b` is the matrix
   `(∑_i Re tr(b_k(i) b_l(i)))_{k,l}` occurring in `HasTraceDensity`, and the preimage in `H` of
   the exponential image of the coordinate box of size `ε` is the exponential box of `J` used by
   `HasExponentialDensity.tendsto_basis`. So the two limits defining the densities agree.
5. `nonempty_orbitMeasures_of_isRegularPoint`: let `δ` be a regular point. The trace form is
   nondegenerate on `centralizerLie ι n p δ` by step 1 and
   `productMatrixTraceForm_nondegenerate_skewCommutant`, applied to `δ` as a similitude of
   multiplier one whose factors are semisimple. Step 4, with `J` the image of the centralizer and
   the isomorphism `rangeHomeomorph` of step 2, gives a two-sided Haar measure `η` on the
   centralizer of trace density `c`. The Haar measure `μG` is right invariant and regular; `η` is
   regular because the centralizer is second countable, locally compact and pseudometrizable,
   hence σ-compact, and `η` is locally finite. `compatibleMeasureExists` for the closed subgroup
   `H = pointCentralizer ι n p δ` then gives a compatible measure on `LeftQuotient H`, the cosets
   `H g` (`H \ G`), which is the quotient field of `OrbitMeasures`; this completes
   `OrbitMeasures ι n p μG δ c`.

## Assembly

`unitaryRegularStableClassMeasures`: after choosing decidable equality on `ι` classically
(`classical`), given `μG`, `c > 0` and a regular point `γ`, take the
representatives `g_j` of the first part. Stably conjugate points have the same characteristic
polynomial in every factor (`IsStablyConjugate.charpoly_eq`), so every `g_j` is regular, and the
second part gives orbit measures at each `g_j`. These data form a term of
`StableClassMeasures ι n p μG γ c`.

## References

- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*,
  Publ. Math. Univ. Paris VII 15 (1983), §2.9, the setting of the statement. The proof here is
  internal to the Library and follows the two-part outline on the page of the statement.
