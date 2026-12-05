# Values of sections in étale coordinates

The module `Langlands.Cohomology.ArtinComparison.EtaleCoordinateValues` shows that étale
coordinates on a complex scheme are local holomorphic coordinates on its complex points. Let `Y`
be a scheme over `ℂ`, `W` a Zariski open of `Y` and `v₁, …, vₙ` functions on `W` such that the
morphism `W ⟶ 𝔸ⁿ_ℂ` they define is étale. Write `ψ(y) = (v₁(y), …, vₙ(y))` for a complex point
`y` of `Y` (each value is taken to be `0` when `y` is not in `W`). The module proves:

- near every complex point `y` of `W`, `ψ` is a homeomorphism from a neighbourhood of `y` in
  `Y(ℂ)`, contained in the complex points of `W`, onto an open subset of `ℂⁿ`;
- for every Zariski open `U` containing `y` and every section `a` of the structure sheaf over
  `U`, the values of `a` near `y` are `G ∘ ψ` for a function `G` analytic at `ψ(y)`.

These are the local facts behind the statement that a scheme smooth over `ℂ` is a complex
manifold whose holomorphic functions are, locally, analytic functions of étale coordinates
(Serre, *Géométrie algébrique et géométrie analytique*, n° 5; SGA 1, Exposé XII, §1 and the
dictionary of its n° 2 and 3, arXiv:math/0206203v2, beginning on printed p. 239). The
module proves them directly from the Library's manifold structure on complex points of smooth
affine schemes. They are used to transport the analysis of a covering near a strict normal crossings
boundary, written in the coordinates `v`, to the complex points of the scheme.

## Main definitions

- `polynomialPointEquiv n : (Fin n → ℂ) ≃ₜ RingPoint ℂ (ringTest ℂ (MvPolynomial (Fin n) ℂ)) ℂ`,
  the homeomorphism from `ℂⁿ` to the complex points of `Spec ℂ[X₁, …, Xₙ]`.
- `polynomialMap Z c : Z ⟶ ringTest ℂ (MvPolynomial (Fin n) ℂ)`, the morphism of `ℂ`-schemes
  given by global functions `c₁, …, cₙ` on `Z`: Mathlib's `AffineSpace.homOfVector` followed by
  `AffineSpace.SpecIso`.
- `coordinateValues c p = (c₁(p), …, cₙ(p))`, the values at a complex point `p` of an affine
  `ℂ`-scheme `Z` (by `Analytic.regularEvaluation`).
- `etaleCoordinateValues W v y`, the function `ψ` above:
  `complexLocalValue Y W ((sectionsCoordEquiv W).symm (v i)) y` in coordinate `i`, where
  `sectionsCoordEquiv W` identifies sections of `Y` over `W` with global functions on `W`.

## Main results

- `isLocalHomeomorph_coordinateValues`: for an affine `ℂ`-scheme `Z` and global functions `c`
  with `AffineSpace.homOfVector Z.hom c` étale, `coordinateValues c` is a local homeomorphism
  on the complex points of `Z`.
- `exists_analyticAt_regularEvaluation`: in the same situation, for every complex point `p₀`
  and every global function `a` on `Z`, there is `G` analytic at `coordinateValues c p₀` with
  `a(p) = G (coordinateValues c p)` for `p` near `p₀`.
- `exists_openPartialHomeomorph_etaleCoordinateValues`: if
  `AffineSpace.homOfVector (W.ι ≫ Y.hom) v` is étale and `y` is a complex point of `W`, there
  is an open partial homeomorphism `e` from `Y(ℂ)` to `ℂⁿ` with `y` in its source, every point
  of whose source lies in `W`, and which agrees with `etaleCoordinateValues W v` on its source.
- `exists_analyticAt_complexLocalValue`: under the same hypothesis, for a section `a` over a
  Zariski open `U` and a complex point `y` of `U ∩ W`, there is `G` analytic at
  `etaleCoordinateValues W v y` with
  `complexLocalValue Y U a y' = G (etaleCoordinateValues W v y')` for `y'` near `y`.

Auxiliary results: `smoothOfRelativeDimension_of_etale` (étale coordinates make `Z` smooth of
relative dimension `n`), `appTop_polynomialMap`, `polynomialPointEquiv_symm_comp`,
`complexLocalValue_openOverι` (on an affine open `V ≤ U` the value of a section over `U` is the
regular evaluation of its restriction), `etale_homOfVector_homOfLE` (étale coordinates restrict
to smaller opens), `etaleCoordinateValues_openOverι`, `exists_isAffineOpen_lift`,
`mem_of_complexPoint_openOverι`, `isOpenEmbedding_openOverι`.

## Proof

*Polynomial ring.* `polynomialPointEquiv n` is composed of the Library homeomorphisms
`AlgPoint.polynomialPointHomeomorph` (points of `ℂ[X]` are vectors) and
`affineSchemePointHomeomorph` (points of an affine scheme are algebra homomorphisms from its
coordinate ring). Under it the regular function corresponding to a polynomial `P` evaluates to
`P(x)` (`regularEvaluation_polynomialPointEquiv`), so the inverse is given by the coordinates
`Xᵢ`. Since polynomials are analytic (Mathlib's `AnalyticAt.aeval_mvPolynomial`), the
criterion `contMDiff_iff_regularAnalytic` of the Library's regular atlas on a smooth affine
scheme shows that `polynomialPointEquiv n` is analytic for the manifold structure of
`Spec ℂ[X₁, …, Xₙ]` (`contMDiff_polynomialPointEquiv`), which is smooth of relative dimension
`n` (`smoothOfRelativeDimension_polynomial`, via Mathlib's standard smooth algebras).

*Affine schemes.* `polynomialMap Z c` is étale when `AffineSpace.homOfVector Z.hom c` is, and it
pulls the coordinate `Xᵢ` back to `cᵢ` (`appTop_polynomialMap`, from Mathlib's
`AffineSpace.homOfVector_appTop_coord` and `AffineSpace.SpecIso_inv_appTop_coord`). Composing
the étale morphism with the smooth structure morphism of `Spec ℂ[X₁, …, Xₙ]` shows that `Z` is
smooth of relative dimension `0 + n = n`. Hence the Library theorem
`smoothAffine_isLocalDiffeomorph_etale` applies: postcomposition with `polynomialMap Z c` is a
local analytic diffeomorphism of complex points. Following it by `(polynomialPointEquiv n)⁻¹`
gives `coordinateValues c` (`polynomialPointEquiv_symm_comp`, by
`Analytic.regularEvaluation_postcomp`), which is therefore a local homeomorphism. For the
analyticity of values, let `h` be the local inverse of the diffeomorphism near `p₀`; the
function `G(x) = a(h(polynomialPointEquiv n x))` is analytic at `coordinateValues c p₀` as a
composite of analytic maps (`smoothAffine_contMDiff_regularEvaluation`,
`contMDiffAt_localInverse`, `contMDiff_polynomialPointEquiv`; analytic and `C^ω` agree over
`ℂ`), and `a(p) = G(coordinateValues c p)` near `p₀` because `h` inverts the diffeomorphism
there.

*Zariski opens.* Given `y` in `W` (and in `U`), Mathlib's `exists_isAffineOpen_mem_and_subset`
gives an affine open `V ∋ y` inside `W` (and `U`), and `exists_rationalPoint_lift` lifts `y` to
a complex point `q` of `V`. The restrictions `cᵢ` of `vᵢ` to `V` again define an étale morphism
(`etale_homOfVector_homOfLE`, from Mathlib's `AffineSpace.comp_homOfVector`, since the inclusion
`V ⟶ W` is an open immersion). On complex points of `V`, `etaleCoordinateValues W v` is
`coordinateValues c` (`etaleCoordinateValues_openOverι`, from the Library lemma
`localValue_openOver` and the computation `appTop_homOfLE_appLE` of the restriction from `W` to
`V`), and the value of a section over `U` is the regular evaluation of its restriction to `V`
(`complexLocalValue_openOverι`). The complex points of `V` form an open subspace of `Y(ℂ)`
(`isOpenEmbedding_openOverι`, the Library's `isOpenEmbedding_schemePointMap`), and on the
affine scheme `V` the scheme-point topology is the affine one (`schemePointTopology_eq_affine`).
The partial homeomorphism `e` is the inverse of this open embedding followed by the local
homeomorphism `coordinateValues c` at `q`; its source lies in the complex points of `V ⊆ W`
(`mem_of_complexPoint_openOverι`). The analytic function `G` of the last result is the one
given by `exists_analyticAt_regularEvaluation` on `V`, transported along the open embedding
with `IsOpenEmbedding.map_nhds_eq`.
