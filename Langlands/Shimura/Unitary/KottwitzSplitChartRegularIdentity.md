# Kottwitz's matching at the regular semisimple elements of the split charts

Let `E` be totally real, `K` a CM quadratic extension of `E`, `σ` a second kind involution of a
`K`-algebra `A`, and `c` an unramified chart of size `n` above a prime `p` at which every place of
`E` splits in `K` (`IsSplitAbovePrime E K p`). Let `D` be a local test datum (`TestDatum`, module
`KottwitzLocalTestDatum`), with unramified extension `L` of `ℚ_p` of degree `f j`
(`f = localDegree p θ nfun`) and test function `φ_j = D.phi` on the extension group, and `B` a
spherical base change datum for `D` (`SphericalBaseChange`), whose function `f_j = B.fj` on the
base group `G(ℚ_p)` is a base change of `φ_j`.

The stable orbital matching identity of Kottwitz (*On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §5, pp. 662–663; the Library's statement
is `StableOrbitalMatchingIdentity`, module `KottwitzStableOrbitalMatching`) is reduced, at the
split charts, to six parts at each regular semisimple element (module
`KottwitzSplitChartRegularParts`) and a passage from the regular semisimple elements to all
elements (module `KottwitzSplitChartMatchingReduction`). This module proves Parts 5 and 6 at every regular
semisimple element from the base change fundamental lemma for `GL_n` (`fundamentalLemma`, module
`FundamentalLemma`, in the form `fundamentalLemma_twistedMatchingVia` of the module
`FundamentalLemmaTwistedMatching`), and assembles the regular case.

## Main theorems

- `splitChartRegularOrbitalIdentity : SplitChartRegularOrbitalIdentityStatement` (Part 5). At
  every split chart and every regular semisimple `γ` of the base group,
  `RegularOrbitalIdentityAt B γ` holds: for `x` stably conjugate to `γ` and `δ` in the extension
  group whose norm is stably conjugate to `γ`, ambient Haar measures giving the hyperspecial
  levels volume one, norm associated centralizer Haar measures and compatible quotient
  measures, the orbital integral of `f_j` at `x` and the twisted orbital integral of `φ_j` at `δ`
  converge and are equal.
- `splitChartRegularOrbitalVanishing : SplitChartRegularOrbitalVanishingStatement` (Part 6). At
  every split chart and every regular semisimple `γ` that is not the norm of an element of the
  extension group, `RegularOrbitalVanishingAt B γ` holds: at every `x` stably conjugate to `γ`
  the orbital integral of `f_j` converges and vanishes, for every ambient Haar measure giving
  the hyperspecial level volume one, every centralizer Haar measure and every compatible
  quotient measure.
- `splitChartRegularStableOrbitalMatching : SplitChartRegularStableOrbitalMatchingStatement`:
  the matching clause of `StableOrbitalMatchingIdentity` at every regular semisimple element of
  every split chart. It is `splitChartRegularStableOrbitalMatching_of_parts` applied to Parts 1–4
  at the split charts (`stableClassIsConjugacyClassAt_of_split`,
  `normFibreIsTwistedClassAt_of_split`, `centralizerSplitRanksAgreeAt_of_split`,
  `tangentHaarNormAssociatedAt_of_split`, in the modules `KottwitzSplitChartPoints`,
  `KottwitzSplitChartNormFibre`, `KottwitzSplitChartCentralizer` and
  `KottwitzSplitChartTangentHaar`) and to the two theorems above.
- `splitChartStableOrbitalMatching_of_passage`: the passage statement
  `SplitChartSingularPassageStatement` (from the regular semisimple elements to all elements)
  implies `SplitChartStableOrbitalMatchingStatement`, the stable orbital matching identity at
  every split chart. This is `splitChartStableOrbitalMatching_of_regular_of_passage` applied to
  `splitChartRegularStableOrbitalMatching`. This module does not prove the passage statement.

## Proof

**Positive rank.** `TestDatum.rank_pos`: a test datum forces `0 < n`. For `n = 0` the chart
identifies `ℚ_p ⊗ A` with a product of matrix rings of size `0`, so `ℚ_p ⊗ A` is a subsingleton.
Then both integrality conditions of the level are vacuous, so the level is the whole group,
and every pair `(1, l)` is a similitude, so the multiplier maps the group onto `ℚ_p^×`. The
level is compact (`D.baseCompact`), so `ℚ_p^×` would be compact, its image `ℚ_p ∖ {0}` in `ℚ_p`
closed, and `0` not in its closure, which fails in the nontrivially normed field `ℚ_p`. The
statement-level theorems therefore write `n = r + 1`.

**Coordinates.** At a split chart of size `r + 1`, `baseCoordinates` (module
`KottwitzSplitChartCoordinates`) identifies the base group with
`Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)`, and `extensionCoordinates` identifies the extension
group with `Π_{w upper} GL_{r+1}(K_w ⊗_{ℚ_p} L) × GL_1(L)`, intertwining the norm and the
twist with the componentwise ones. For each upper place `w`, factor data `F w`
(`SplitFactorData`, obtained from `nonempty_splitFactorData`) split `K_w ⊗ L` into `m_w + 1`
copies of an unramified extension `L'_w` of `K_w` of degree `d_w`.

**Matching on each factor.**

- `multiplier_twistedMatchingVia`: on `GL_1`, the multiplier test function on `GL_1(L)` matches
  its unramified base change to `GL_1(ℚ_p)` at an exact norm, through scalar extension of the
  centralizer. This is `fundamentalLemma_twistedMatchingVia` for `L / ℚ_p` and `n = 1`; every
  element of `GL_1` is regular semisimple.
- `upperFactor_twistedMatchingVia`: on the factor `GL_{r+1}(K_w ⊗ L)` of an upper place `w`, at
  an exact regular norm, the product of the factor test functions in the twisted factor
  coordinates (`upperFactorFunction`) matches the unramified base change to `GL_{r+1}(K_w)` of
  their product in the spherical Hecke algebra of `GL_{r+1}(L'_w)`, for the transported product
  measure `upperFactorHaar`. This is `factor_twistedMatchingVia` (module
  `KottwitzSplitChartFactorMatching`) applied to the concordance `(F w).concord` given by the
  fundamental lemma for `L'_w / K_w`.

**Products.** `extensionProduct_twistedMatchingVia` combines these through
`TwistedMatchingVia.fintype_pi` and `TwistedMatchingVia.prodMap`: the product
`canonicalExtensionFunction` of the factor and multiplier test functions matches
`splitProductBaseChange`, the product of their base changes, for the product measures
`canonicalExtensionHaar` and `baseProductHaar`. The centralizers of regular semisimple elements
of `GL_{r+1}` and all centralizers in `GL_1` are commutative (`glCentralizer_mul_comm`), as the
two product lemmas require.

**Back to the groups.** `base_twistedMatchingVia` transports this along `baseCoordinates`: a Haar
measure giving the hyperspecial level volume one is carried to `baseProductHaar`
(`eq_map_baseCoordinates_symm`), and `f_j` in these coordinates is `splitProductBaseChange`
(`complexHeckeFunction_fj_eq_splitProductBaseChange`, module
`KottwitzSplitChartHeckeIdentification`). `regular_twistedMatchingVia` then transports the
extension side along `canonicalExtensionCoordinates`, the coordinates `extensionCoordinates`
with the multiplier factor carried to `CanonicalMultiplierGroup`, the group `GL_1(L)` with the
canonical topology of `L`: a Haar measure giving the extension level volume one is carried to
`canonicalExtensionHaar` (`map_canonicalExtensionCoordinates`), and `φ_j` in these coordinates is
`canonicalExtensionFunction` (`canonicalExtensionFunction_coordinates`). Given `x` stably
conjugate to a regular semisimple `γ` and `δ` with norm stably conjugate to `γ`, some `h`
makes `h⁻¹ δ τ(h)` an exact norm of `x` (`exists_twistedConj_norm_eq_extendPoints`), and
`TwistedMatchingVia.of_twistedConj_right` moves the matching back to `δ`. The isomorphism of
centralizers is `t ↦ h t_L h⁻¹`, where `t_L` is `t` viewed in the extension group.

**Part 5.** `regularOrbitalIdentityAt_of_split`: the centralizer measures in
`RegularOrbitalIdentityAt` are norm associated, so they correspond under the isomorphism of
centralizers of `regular_twistedMatchingVia` (`eq_map_of_isNormAssociatedHaar`, module
`KottwitzSplitChartOrbitalTransport`, which uses that the characteristic polynomials of `x` in
the charts are separable). The matching then gives the integrability and the identity.

**Part 6.** `base_twistedMatchingVia_zero`: if the coordinates of `x` at the upper places are
regular semisimple and one of them, or the multiplier coordinate, is not a norm, then `f_j`
matches the zero function through the identity of the centralizer of `x`. Each coordinate
matches itself, or the zero function when it is not a norm (`TwistedMatchingVia.ite`, using the
vanishing half of the fundamental lemma and `isClosedEmbedding_glOrbit`). The product of the
right-hand sides is zero, and the product is transported along `baseCoordinates` as before.
`exists_isNormOf_of_isNorm_baseCoordinates` shows that if all the coordinates are norms, then
every `γ` stably conjugate to `x` is the norm of an element of the extension group. So when `γ`
is not a norm, `regularOrbitalVanishingAt_of_split` applies the zero matching with equal
centralizer measures on both sides, and `twistedOrbitalIntegral_zero_function` gives the value
`0`.

## Other statements

Generic lemmas on twisted matching, in the namespace `Langlands.TraceFormula`:

- `TwistedMatchingVia.fintype_pi`: twisted matching is preserved by finite products over any
  nonempty finite index type, through the product of the isomorphisms of twisted centralizers,
  when the twisted centralizers on the first side are commutative.
- `TwistedMatchingVia.prodMap`: the same for binary products with the product twists.
- `TwistedMatchingVia.self`, `TwistedMatchingVia.zero_right`, `TwistedMatchingVia.ite`: when the
  twisted orbit map at `δ` is a closed embedding, a continuous compactly supported `f` matches
  itself through the identity of the twisted centralizer. It matches the zero function when its
  twisted orbital integrals at `δ` vanish for all compatible quotient measures. `ite` combines
  the two cases according to a proposition `P`.
- `twistedOrbitalIntegral_zero_function`: the twisted orbital integral of `0` is `0`.
- `mem_twistedCentralizer_prodMap`: the components of an element of the twisted centralizer of
  a product twist lie in the twisted centralizers of the components.
- `hasCompactSupport_prod_apply`: a product of compactly supported functions of the coordinates
  of a finite product of Hausdorff spaces has compact support.

Objects at a split chart, in the namespace `Langlands.Shimura.KottwitzLocal`:

- `CanonicalMultiplierGroup D`: the group `GL_1(L)` with the canonical topology of `L`, its Borel
  σ-algebra and the standard instances; `canonicalMultiplierTwist D` is the Frobenius of `L`
  acting on it entrywise; `canonicalMultiplierHaar D` is the normalized spherical Haar measure
  (`canonicalMultiplierHaar_level`: the spherical subgroup has volume one), and
  `isOpen_canonicalMultiplier_sphericalSubgroup` says the spherical subgroup is open.
- `upperFactorHaar`, `upperFactorFunction` (with `continuous_upperFactorFunction`,
  `hasCompactSupport_upperFactorFunction`): the measure and the function on the factor
  `GL_{r+1}(K_w ⊗ L)` described above.
- `CanonicalExtensionProduct D`, `canonicalExtensionTwist D`, `canonicalExtensionHaar D F`,
  `canonicalExtensionFunction D hsplit F`: the product
  `Π_{w upper} GL_{r+1}(K_w ⊗ L) × CanonicalMultiplierGroup D`, with the componentwise
  Frobenius (`continuous_canonicalExtensionTwist`, `continuous_canonicalMultiplierTwist`), the
  product measure and the product of the factor and multiplier test functions.
- `nonempty_upperPlace`: at a split prime there is an upper place.
- `multiplierCanonicalEquiv D`: the identity of `GL_1(L)` from the topology of the local data of
  `L` to `CanonicalMultiplierGroup D`; `canonicalExtensionCoordinates D hsplit` with its
  component, twist and norm lemmas (`canonicalExtensionCoordinates_fst`, `_snd`, `_twist`,
  `_norm_fst`, `_norm_snd`).
