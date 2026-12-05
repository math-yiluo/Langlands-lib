# The opposite Jacquet obstruction for comparison-shuffle profiles

`kp_not_isUnitarizable_of_comparisonJacquetPolynomials` (module `KPComparisonJacquetPolynomialObstruction`) needs annihilating polynomials for two elements acting on the normalized Jacquet modules of \(\pi\) along a block shape and its reversal, an element with an opposite Iwahori contraction basis, and a lift of the block reversal. This module supplies all of them for the uniform covered Levi with \(k + 2\) blocks when \(\pi\) embeds in a regular cuspidal induction, with roots read off from the Jacquet profiles of \(\pi\). It deduces a non-unitarizability criterion from an inequality between the norms of last and first profile labels, and the case of comparison-shuffle profiles.

## Polynomials and intertwiners

For complex vector spaces \(V, W\), a linear map \(f : V \to W\) and endomorphisms \(S\) of \(V\) and \(T\) of \(W\) with \(f(Sv) = T(fv)\):

- `Langlands.ModuleEnd.aeval_apply_of_intertwine`: \(f(p(S)v) = p(T)(fv)\) for every polynomial \(p\) (induction on \(p\), through the powers of \(S\) and \(T\)).
- `Langlands.ModuleEnd.aeval_eq_zero_of_injective_intertwine`: if \(f\) is injective and \(p(T) = 0\), then \(p(S) = 0\).

## The contracting central element

`kpHasOppositeIwahoriContractionBasis_of_pos` holds in any positive rank \(N\): for a central cocycle of \(\mathrm{GL}_N(F)\) over a nonarchimedean local field \(F\) with values in the \(n\)-th roots of unity, a local splitting \(D\), \((n : F) \neq 0\) and any block shape, a central element of the covered Levi whose block-scalar projection has strictly increasing valuations has an opposite Iwahori contraction basis for the split radicals. This is the Library theorem `kpHasOppositeIwahoriContractionBasis`, stated there for rank \(m + 1\).

The uniform construction has the following setting, used for the rest of the module. \(F\) is a nonarchimedean local field, \(\sigma\) a central cocycle of \(\mathrm{GL}_{(k+2)d}(F)\) with values in the \(n\)-th roots of unity, and the cover carries the topology of a local splitting \(D\). \(B\) is the uniform shape with \(k + 2\) blocks of size \(d > 0\). The block cocycles are \(\kappa\), the pairing is \(H\) and the integer is \(c\). `mB` is a comparison (`NormalizedTwoCocycle.MapData`) from the block cocycle `blockLeviCocycle B κ H c` to \(\sigma\) over the Levi embedding of \(B\), identity on coefficients. The statements about normalized Jacquet modules and induction also assume \((n : F) \neq 0\); the strict monotonicity of valuations assumes \(n \neq 0\). Let \(\varpi\) be the uniformizer of \(F\), and `coveredLeviBlockScalarPower B σ κ H c mB n i a` the \(n\)-th power of the lift (through `mB`) of the scalar \(a\) in block \(i\), central in the covered Levi (`coveredLeviBlockScalarPower_mem_center`).
- `kpUniformDominantScalar` (definition): the product over all blocks \(i\) of these central elements for \(a = \varpi^{k + 1 - i}\); it is central in the covered Levi.
- `projection_kpUniformDominantScalar`: its projection is the block scalar matrix with \((\varpi^{k+1-i})^n\) in block \(i\). The proof computes the projection of each factor (`projection_coveredLeviBlockScalarPower`) and of products over finite sets of blocks by induction, since the general linear group is not commutative.
- `strictMono_valuation_kpUniformDominantScalar`: for \(n \neq 0\) the valuations of these block scalars, \(v(\varpi)^{(k+1-i)n}\), strictly increase with \(i\), because \(0 < v(\varpi) < 1\).

## Nonvanishing of the Jacquet module

`nontrivial_kpLeviJacquet_of_injective`: if a nonzero representation \(Y\) of the covered Levi of the full root set embeds in the induction of \(A\) from the uniform covered Levi, its Jacquet module along the uniform covered Levi is nonzero. Otherwise the first adjunction `kpLeviFirstAdjunction` would make the embedding zero.

## The opposite Jacquet obstruction with polynomials

`kp_not_isUnitarizable_of_jacquetPolynomials` (for any block shape \(B\), local splitting \(D\) and \((n : F) \neq 0\)) is the statement of `kp_not_isUnitarizable_of_comparisonJacquetPolynomials`, with the same independent universe `v` for the carrier of \(\pi\), in which the comparison parameters \(k, a, b\) and the two comparison conditions on roots are replaced by the single hypothesis \(\lVert c\rVert^{-1} < \lVert c'\rVert\) for all roots \(c\) of \(p\) and \(c'\) of \(p'\). The later statements of this module specialize the carrier universe to the universe of \(F\). Its proof is the same application of `Aubert.General.not_isUnitarizable_of_oppositeJacquet_polynomial_norms` through `kpOppositeNormalizedJacquetReversalIso` and `kpParabolicModulus_mul_opposite`.

## Polynomials from Jacquet profiles

`exists_kpUniformProfileJacquetPolynomials`. Let \(\tau\) be an irreducible genuine representation of the uniform covered Levi with \(k + 2\) blocks, on which the \(n\)-th power of the lifted uniformizer in block \(i\) acts by a scalar `zf i`. Let \(A\) be the transport of \(\tau\) to the covered standard Levi; suppose \(A\) is cuspidal (`IsKPStandardCuspidal`, which holds for metaplectic tensor products of quasicuspidal blocks by `isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct`) with regular central character \(\chi\) (`IsKPUniformRegularCharacter`). Let \(\pi\) be a nonzero genuine representation of the whole cover whose transport \(Y\) to the covered Levi of the full root set embeds in the induction of \(A\). Then there exist:

- a lift \(w\) of `B.reverseMatrix F` (any preimage under the projection);
- the element \(g\) = `kpUniformDominantScalar`, which commutes with the covered Levi because it is central there, with the opposite Iwahori basis of `kpHasOppositeIwahoriContractionBasis_of_pos`;
- the central block scalar \(z\) of the last block;
- a nonzero polynomial \(p\) annihilating \(z\) on the normalized Jacquet module of \(\pi\) along \(B\), which is nonzero, each of whose roots has norm \(\lVert zf_{e(\mathrm{last})}\rVert\) for a Jacquet profile \(e\) of \(Y\) (`HasKPUniformProfile`);
- a polynomial \(p'\) annihilating the reversed element `kpReverseLeviEquiv σ B w hw D z` on the normalized Jacquet module along `B.reverse`, each of whose roots has norm \(\lVert zf_{q(0)}\rVert\) for a Jacquet profile \(q\) of \(Y\).

The isomorphism `kpNormalizedJacquetShapeIso` identifies the normalized Jacquet module of \(\pi\) along \(B\), pulled back to the standard Levi, with the Jacquet module of \(Y\). It carries \(z\) to `kpUniformBlockScalarCenter` of the last block. By `aeval_kpUniformJacquet_eq_zero_of_profiles` (module `KPProfileJacquetAnnihilator`), the product \(p\) of the linear factors at the profile scalars `kpUniformProfileScalar χ e t` over the profiles \(e\) of \(Y\) annihilates that element. The intertwining lemma transports this to \(z\). The product is monic, hence nonzero, and the Jacquet module is nonzero by the previous section. By `norm_kpUniformProfileScalar_of_projection_eq_prod` (module `KPProfileScalarNorms`), applied to the one-block set of the last block, a root for the profile \(e\) has norm \(\lVert zf_{e(\mathrm{last})}\rVert\).

The reversed element lies in the covered Levi of `B.reverse`, which for the uniform shape is \(B\) itself (`uniform_reverse` holds by definition), so it acts on the same Jacquet module. It is central because conjugation by \(w\) is an isomorphism of covered Levis. By `coveredLeviBlockProjection_kpReverseLeviEquiv` its block projection is the reversal of the scalar \(\varpi^n\) in the last block, that is \(\varpi^n\) in the first block. So it has the projection of `kpUniformBlockScalarCenter` of the first block. The product \(p'\) of the linear factors at its profile scalars over the profiles of \(Y\) annihilates it in the same way, and a root for the profile \(q\) has norm \(\lVert zf_{q(0)}\rVert\).

## The obstructions

- `kp_not_isUnitarizable_of_uniformProfileNorms`: in the setting above, if \(\pi\) is admissible and \(\lVert zf_{e(\mathrm{last})}\rVert^{-1} < \lVert zf_{q(0)}\rVert\) for any two Jacquet profiles \(e, q\) of \(Y\), then \(\pi\) is not unitarizable. This combines the two previous sections.
- `kp_not_isUnitarizable_of_comparisonShuffleProfiles`: let \(k > 0\), \(k < a < k + 1\) and \(0 < b < 1\), with \(\lVert zf_i\rVert = b^{x_i - e}\) (`reducibilityComparisonCenteredNorm`). Here \(x = [a, k, \dots, 1, 0]\) is the comparison word `reducibilityComparisonWord k a` and \(e\) its mean. If \(\pi\) is admissible and every Jacquet profile of \(Y\) is a comparison shuffle (`IsReducibilityComparisonShuffle`), then \(\pi\) is not unitarizable. The roots of \(p\) then satisfy `IsComparisonLastLabelPolynomial` and those of \(p'\) satisfy `IsComparisonFirstLabelPolynomial`, and `kp_not_isUnitarizable_of_comparisonJacquetPolynomials` applies.

These are the Jacquet-module inputs of the opposite-Jacquet argument in the non-integer case of the proof of Lapid and Mínguez, Appendix A, Lemma A.3 (manuscript pp. 46–47), which Kaplan, Lapid and Zou, §7.1 (printed p. 1082), follow for Kazhdan–Patterson covers. There the bound on the minimal Jacquet module of the socle by the words \(\varrho_i\) restricts the last exponent, and the block reversal relates the opposite Jacquet module to the first exponents.
