# Twisted matching on one factor of a split chart

Let `D` be a test datum for an unramified chart above `p`, with unramified extension `L` of
`ℚ_p` and arithmetic Frobenius `φ`, and let `w` be a place of `K` above `p`. The factor
`K_w ⊗[ℚ_p] L` is an algebra over `splitPlaceField w` (the completion `K_w` as a `p`-adic
field, module `KottwitzSplitChartFactorConcordance`) by the left factor. `factorFrobeniusOver
D w` is `1 ⊗ φ` over `K_w`. It makes `K_w ⊗ L` a cyclic `K_w`-algebra of degree
`[L : ℚ_p] = localDegree p θ nfun * j`. This module checks the hypotheses of the generic exact-norm
matching (module `ExactNormTwistedMatching`) for this factor. It then turns the fundamental lemma
on the factor into a twisted matching.

## The factor algebra

- `factor_algebraMap_injective`: `K_w → K_w ⊗[ℚ_p] L` is injective. `K_w` is flat over `ℚ_p` and
  `ℚ_p → L` is injective (`Algebra.TensorProduct.includeLeft_injective`).
- `comm_factorFrobenius`, `comm_symm_map_ofId`: after the commutation `K_w ⊗ L ≅ L ⊗ K_w` of the
  tensor factors, `1 ⊗ φ` becomes `φ ⊗ 1`. The image of `ℚ_p ⊗ K_w` becomes the scalars
  `k ⊗ 1`.
- `factorFrobeniusOver_fixed_iff`: the fixed points of `1 ⊗ φ` are exactly the scalars `K_w`.
  The fixed points of `φ` on `L` are `ℚ_p` (`extensionFrobenius_fixed`). Fixed points descend along
  the flat extension `⊗ K_w` (`tensorProductMap_fixed_mem_range`, module
  `KottwitzSplitChartDescent`).
- `factorFrobeniusOver_pow_eq_one`: `(1 ⊗ φ)^{[L : ℚ_p]} = 1`, from cyclicity
  (`isCyclicAlgebra_factorFrobeniusOver`).

## Topology

`K_w` carries its canonical topology, `K_w ⊗ L` the module topology over `K_w`
(`factorTopology`), and the general linear groups the topologies induced from their matrix
algebras.

- `factorGeneralLinear_locallyCompact_t2`: `GL_m(K_w ⊗ L)` is locally compact and Hausdorff. It
  embeds as a closed subset of the product of matrices with the opposite matrices
  (`Units.isClosedEmbedding_embedProduct`).
- `continuous_factor_algebraMap`: `K_w → K_w ⊗ L` is continuous.
- `padicGeneralLinear_secondCountable`: `GL_m(F)` of a `p`-adic field `F` with its canonical
  topology is second countable. `F` is a finite-dimensional `ℚ_p`-space with the module topology
  (`secondCountable_of_isModuleTopology`, module `KottwitzSplitChartCoordinates`).

## The matching

`factor_twistedMatchingVia`: let `cc : K_w ⊗ L ≃ (L'_w)^{m+1}` be twisted coordinates in the factor
field `L'_w = factorField D w e`, with `(m + 1) d = [L : ℚ_p]`, `τ` cyclic of degree `d`, the shift
and wrap relations, and `cc` a homeomorphism. These are the data that
`exists_factorCoordinates_concordance` provides. Let `f` on `GL_{r+1}(K_w)` and `φ` on
`GL_{r+1}(K_w ⊗ L)` be continuous with compact support and concordant for `1 ⊗ φ`
(`AreConcordant`). Let `x ∈ GL_{r+1}(K_w)` be regular semisimple and `δ ∈ GL_{r+1}(K_w ⊗ L)` have
exact norm `N(δ) = x`. Then `f` and `φ` match at `x` and `δ` through
`factorCentralizerEquiv D w hx hn`. This is scalar extension from the centralizer of `x` onto the
`(1 ⊗ φ)`-twisted centralizer of `δ` (`exactNormGLCentralizerEquiv` for this factor, with the
facts above; `factorCentralizerEquiv_apply_val`).

Proof. Concordance at the associated pair `(δ, x)` (conjugator `1`) is the concordance hypothesis
of `twistedMatchingVia_of_concordAt`. The conjugacy orbit map of `x` is a closed embedding
(`isClosedEmbedding_glOrbit`). For the twisted orbit of `δ`, the coordinates
`κ = cyclicProductGLCoordinates cc` identify `GL_{r+1}(K_w ⊗ L)` with `GL_{r+1}(L'_w)^{m+1}`, with
the shift and wrap relations (`cyclicProductGLCoordinates_shift`,
`cyclicProductGLCoordinates_wrap`). The ordered product of the coordinates of `δ` is
`τ`-norm-associated with `x` (`cyclicProductGLCoordinates_normAssociated_iff`), so its
`τ`-twisted orbit map in `GL_{r+1}(L'_w)` is a closed embedding
(`isClosedEmbedding_twistedOrbitFunction_of_isNormAssociated`, over the field `L'_w`). Then
`isClosedEmbedding_twistedOrbitFunction_cyclicProduct` gives the closed embedding for `δ`.

## Sources

The concordance is the fundamental lemma for unramified base change (Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle*, 2011,
§I.6.6, Théorème, printed p. 47), in the form transported to the factor in
`KottwitzSplitChartFactorConcordance`. The module follows no specific published proof.
