# Realized ordinary transfer tensors at every level

`Langlands.Stabilization.Ordinary.RealizedLevels.fitsStatement` proves
`FitsStatement F G Z ζ Lv` of `RealizedLevels`. Fix a global component
\(i\), a central datum `A` with `Matches Z ζ i A` and `ArchFits`, and a
level `L` whose set of places \(V\) contains every infinite place. The
proof follows the two conditions of `CentralDatum.Level.mem_space` for
an elementary tensor of `Lv.tests ζ`.

## The local test

By `level_tprod` and `LocalLabels.prod_blocks`, evaluation is a product
of the joint archimedean value and the individual values at the finite
places in \(V\). The archimedean function on the infinite adelic group
is plot-smooth. The criterion `coordinateSmooth_iff_completions` checks a
plot at each completion. At a real place one also composes with the real
inclusion into the complex numbers. The comparison
`baseChangeCoeffEquiv_eq_affineBaseChange` identifies the coefficient map
in the localization with affine base change. The smoothness criterion for
base change and postcomposition by the component isomorphism then supply
a plot for the joint test. The manifold characterization of plot smoothness
gives continuity. At the finite places the localization is continuous by
`ComponentLocalization.continuous_placeEquiv_symm` and `toPlacePoints_atPlace`.
The product of the finite factors is locally constant. Inserting a local
tuple by `ofPlaces` thus gives continuity on the local height domain.

For a tuple of local torus points, insert its coefficient points with
identity coordinates outside \(V\). The first assertion of `centralHeight`,
which uses the localization compatibility of the torus embeddings, shows
that embedding the inserted adelic point gives the insertion of the
embedded tuple. The character on this point is `ζ.onPlaces V`, by
[`character_ofPlaces`](RealizedEnlargement.md). Conversely, a point of the local centre gives a
point of `A.Z` by insertion. Use `Matches.image` to lift it to the adelic
torus and `GlobalCentralTorus.toPlacePoints_surjective` to lift the
coordinates in \(V\). Inserting the resulting tuple gives the original
central point after embedding. By `Matches.character` its product character
agrees with `L.character`. The identification `pointsEquiv` of the two
local point models now turns `LocalLabels.pointEval_central` into inverse
central equivariance of `level`.

Take the compact representatives from the joint test at infinity and from
each finite test. Joining these coordinates and applying `pointsEquiv`
gives a compact set in the local coefficient model. Its preimage in the
local height domain is compact since the domain is closed, by
`Matches.image` and `CentralFibre.closed_domain_map`. At a nonzero value
all factors are nonzero. The torus translates putting the factors in their
compact sets assemble into a single element of the local centre by the
insertion calculation. The product of this closed centre with the compact
set is closed, so it contains the topological support as well.

## Extension and lift

`CentralFibre.extend_mem` carries the continuous test conditions to the
adelic height domain. The outside unit is locally constant, and the away
coordinate depends only on the finite adelic projection since all infinite
places lie in \(V\). If the outside unit vanishes, the extended value is
zero. Otherwise the away coordinate belongs to the product of `L.K` and
the away centre. The compact subgroup has zero additive height and the
central factor has allowed height. Thus `fst_mem_heightSubgroup` puts the
inside coordinate in the local height domain. The extension therefore
agrees everywhere on the adelic height domain with the product of the
smooth archimedean function and the locally constant finite function
including the outside unit. This uses the level's own `L.K` and requires
no `OutsideFits` hypothesis.

`ArchFits` maps `A.D.K` into the joint compact subgroup of the test.
The left and right translates of the joint function lie in one
finite-dimensional space \(U\). For each family of translates \(u_k\),
map \(U^*\) to functions of \(k\) by \(\ell\mapsto(k\mapsto\ell(u_k))\).
Point evaluations give the required coefficient functions in the image.
The sum of the images for inverse left translations and right translations
is a single finite-dimensional bound.

Finally `Matches.haar` supplies Haar positivity for the projection measure
from the compatible Weil formula. Apply `CentralDatum.exists_project_of_product`
from `Langlands.TraceFormula.Ordinary.SplitProjection`. Its normalized
cutoff yields an ambient Hecke test whose actual norm-one restriction
projects with `A.dz` to the extension. This proves the image condition and
hence membership in `L.space`.
