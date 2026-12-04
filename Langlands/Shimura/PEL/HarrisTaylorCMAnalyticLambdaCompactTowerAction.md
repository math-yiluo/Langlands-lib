# The smooth adelic action on analytic compact cohomology

The colimit of the normalized analytic compact cohomology presheaf over sufficiently small CM levels is a smooth representation of the finite adelic group. A vector coming from level `U` is fixed by the corresponding ordinary compact open subgroup. The translating element on the transporter category is `op (g⁻¹)` for an ordinary finite adelic point `g`.

## Setting

All public declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. They take the setting of [HarrisTaylorCMScaledAnalyticCompactDescent](HarrisTaylorCMScaledAnalyticCompactDescent.md). In particular the normalized CM datum `D` and its signature charts, all explicit moduli premises, a proof of `CMRepresentabilityStatement` supplying smooth `IsHProjective` representing schemes at every small level, the two relative dual scheme premises and the geometric coarse rigidity at every small level are inputs. The analytic field is a complete nontrivially normed ultrametric `F`-algebra field in universe zero. The number field `K`, rational finite place `p` and algebraic representation `ρ` on a finite-dimensional `K`-space specify the coefficient system. There is a `HasDerivedCategory` instance for `ModuleCat.{1} (ULift R)` with `R = HarrisCoefficientIntegers K p` in universe zero. The analytic point fields use universe one.

The complex-level identity takes a scaled level and its self-transporter. The remaining declarations take a place `l : FinitePlacesAbove K p` and natural degree `degree`. The resulting module of cohomology has coefficients in the completion `K_λ = FiniteCompletion K l.1` with carrier in universe one. The finite adelic group and coefficient field have carriers in universe zero.

## Level condition

- `cmHarrisScaledAnalyticCompactComplexMap_eq_id_of_mem` proves that a self-transporter of a scaled level `Y` whose translating element lies in `Y.level.obj.subgroup` acts by the identity of the entire inverse diagram of compact complexes. The original scheme map is the identity by `cmSchemeTower_map_eq_id_of_mem`. The corresponding arrow in the original over-category is the identity by equality of underlying maps, so base change and the separated subcategory give the second scheme equality. For each stage the coefficient map is the canonical identity-restriction map by `cmHarrisTransportSheafMap_eq_of_mem` and the identity law of the fixed Harris diagram. The general identity law `cmFieldAnalyticCompactComplexRestriction_id_of_eq` now applies.
- `cmHarrisScaledAnalyticLambdaCompactCohomology_levelTrivial` sends this complex identity through degreewise homology, the limit of the stage cohomology and extension of scalars. Conjugation by the fixed-level isomorphism gives the identity of the fixed λ-adic cohomology, proving `CMScaledTransportLevelTrivial`.
- `cmHarrisAnalyticLambdaCompactCohomologyTower_isLevelTrivial` applies `isLevelTrivial_cmScaledDescent` to the raise, shift and level-triviality laws. This is the level condition for the descended presheaf.

## Colimit and action

`cmHarrisAnalyticLambdaCompactTowerAction` applies `RestrictedLevelColimit.smoothRep` to the descended presheaf and the proved level condition. This colimit uses the diagram of small levels under inclusions. The action of an opposite-group element on the class of a vector from `U` takes the class of its normalized transporter image at the conjugate level. The `smoothRepPullback` along `inverseOppositeHom` then equips the same carrier with the action of the ordinary finite adelic group. This homomorphism sends `g` to `op (g⁻¹)` and is continuous. The result is `SmoothRep.{0, 0, 1} K_λ D.rationalInvolution.FiniteAdelicPoints`.

- `cmHarrisAnalyticLambdaCompactTowerFixedLeg` takes also a small level `U`. It corestricts the colimit leg at `U` to the fixed vectors of `inverseOpposite U.obj`. Membership in that subgroup supplies membership of `op (g⁻¹)` in `U.obj.subgroup`, so `translate_ι_apply_of_mem` proves the fixed-vector condition.
- `cmHarrisAnalyticLambdaCompactTowerHeckeModule` takes the same level `U` and uses `LevelHecke.heckeModuleFunctor` to give these fixed vectors the action of its level Hecke algebra. Its double-coset operator is the finite coset sum of the translates in the smooth representation.

The construction is for the local analytic levels. An identification of the fixed-vector spaces of the colimit with the corresponding level cohomology and a comparison with the geometric-fibre Galois representation would require additional results.

## Sources and provenance

Harris, *Galois properties of cohomological automorphic forms on GL(n)* (1999), §3, pp. 307–308, uses stable lattices in the algebraic coefficient representation. Section 4, p. 311, takes the inverse system of finite lattice reductions and passes to a lisse coefficient sheaf over the coefficient field. Proposition 4.10 on that page asserts equivariance of the spectral sequences under the specified prime-to-ℓ,p adelic group as those levels vary. That setting motivates the Library construction of normalized transport and its smooth adelic colimit on the analytic tower. The proofs use the Library's normalized transport, identity laws and small-level colimit construction.
