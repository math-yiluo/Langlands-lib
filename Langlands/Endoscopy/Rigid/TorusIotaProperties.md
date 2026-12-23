# Properties of the map `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §4.6, proof of Theorem 4.8 (additivity and
functoriality of the construction, its compatibility with the map (4.2) on `Hom(u, Z)^Γ`, and
its agreement with the Tate–Nakayama isomorphism of §4.3 when `Z = 1`).

The module proves, for the map `iotaMap D hspl X hX` of
`Langlands.Endoscopy.Rigid.TorusIotaMap`, the four properties that `IsKalethaTorusFamily`
(`Langlands.Endoscopy.Rigid.TateNakayamaStatement`) asks of a family `ι`; each theorem is the
corresponding field with `iotaMap D hspl X hX` in place of `ι X hX`. It uses the comparison of
`Langlands.Endoscopy.Rigid.TorusLevelSplitting` between level splittings and fundamental
cocycles, `levelHom_transition` and `correspondsAt_levelHom`
(`Langlands.Endoscopy.Rigid.TorusLevelEvaluation`), `restrictCocycle_levelCocycle`,
`map_levelCocycle`, `inflation_eq_mk` and `sectionCocycle_eq_inflation`
(`Langlands.Endoscopy.Rigid.TorusRigidCocycle`).

The section `PairLevel` needs only `[IsGalois F K]`; the properties assume
`[IsSepClosure F K] [CharZero F]`, as `iotaMap` does.

## A common level for two data

- `pairLevel i j`: the level `boundedLevel (Gal(K/E) ⊓ Gal(K/E')) (n n')` for levels
  `i = (E/F, n)`, `j = (E'/F, n')`; its order is `[EE' : F] n n'` (`pairLevel_order`), and it
  lies above both (`le_pairLevel_left`, `le_pairLevel_right`).
- `smul_combination`: the identity
  `c ((n_b c_a) x + (n_a c_b) y) = (c n_a n_b / n_a)(c_a x) + (c n_a n_b / n_b)(c_b y)`
  of natural-number multiples in an additive group, for `n_a, n_b > 0`.
- `IotaDatum.pairLevel_smul_eq`: for data at levels `(E_a/F, n_a)` and `(E_b/F, n_b)`, with
  elements `μ_a`, `μ_b` and `λ_a = [E_a : F] μ_a`, `λ_b = [E_b : F] μ_b`, the element
  `[EE' : F] μ` of `μ = (n_b [E_a : F]) μ_a + (n_a [E_b : F]) μ_b` equals
  `(N/n_a) λ_a + (N/n_b) λ_b`, where `N` is the order of `pairLevel`.
- `IotaDatum.add`: from data for `a` and `b` and a splitting at `pairLevel`, a datum for
  `a + b` at `pairLevel` with representative `ȳ_a + ȳ_b` and the element `μ` above.

## The four properties

- `iotaMap_add` (`additive`): `ι(a + b) = ι(a) ι(b)`. All three classes are computed at
  `pairLevel` with one splitting (`IotaDatum.toClass_eq_levelCocycle`); the datum `IotaDatum.add`
  has element `(N/n_a) λ_a + (N/n_b) λ_b` by `IotaDatum.pairLevel_smul_eq`, and
  `levelCocycle_mk_add` splits its class into the product.
- `iotaMap_lifts` (`lifts`): for a representative `ȳ'` of `y`, a level `i'` fixing `ȳ'` with
  `N ȳ' = 0` and `n' ȳ'` in the image of `q`, and a rigid cocycle `z` representing `ι(y)`, the
  restriction of `z` to `u` corresponds to `ȳ'` at `i'` (`CorrespondsAt`). The restriction
  of the class is unchanged by central coboundaries (`restrictCocycle_congr`), and for the
  datum's cocycle it is `Ψ_λ` (`restrictCocycle_levelCocycle`). With `n' ȳ' = q(λ')`, both
  `Ψ_λ` and `Ψ_{λ'}` are moved to the level `i ⊔ i'` by `levelHom_transition`; there the two
  elements differ by `N m` with `m ∈ Y` (because `ȳ' - ȳ ∈ I_q Ȳ ⊆ q(Y)`), so the two
  homomorphisms agree (`levelHom_add_order_zsmul`), and `correspondsAt_levelHom` concludes.
- `iotaMap_tateNakayama` (`tateNakayama`): if `Z(K) = 1`, `y` is the image of `λ ∈ Y`, and
  `c` is a fundamental cocycle (`IsFundamentalCocycle inv i c`) at a level `i = (E/F, n)` whose
  group fixes `Y`, then `ι(y)` is the inflation (`schemeInflation`) of a class of
  `H¹(Γ, S(K))` represented by the Tate–Nakayama cochain `c ∪ λ` (`tateNakayamaCochain`).
  The proof uses the datum at the level `(E/F, [E : F])` with `μ = λ`, so that its element is
  `[E : F] λ`; there `N_{E/F} λ = 0` follows from `y` being torsion (`k λ ∈ I Y` for some
  `k > 0`, `isLevelNormZero_of_mem_span`, `Y` torsion free). The splitting `α` is the one of
  `exists_isLevelSplitting_of_isFundamentalCocycle`, with `α(σ)^{[E:F]} = y_c(σ)`, so
  `Ψ_{[E:F] λ}(α(σ)) = Ψ_λ(y_c(σ)) = (c ∪ λ)(σ)` (`levelEval_fundamentalMaps`). Since
  `Z(K) = 1`, the homomorphism on `u` is trivial and the rigid cocycle is the inflation of this
  cocycle (`sectionCocycle_eq_inflation`).
- `iotaMap_natural` (`natural`): for a morphism `(f, f̄, g)` of objects of `𝒯` and classes
  `y`, `y'` with `y'` the image of `y` under `f̄`, `ι(y') = f_*(ι(y))` (`schemeMap`). A datum
  for `y` is chosen at a level fixing both `Y` and `Y' = X_*(S')`
  (`exists_iotaDatum`, `exists_openNormalSubgroup_fixing`); its image under `f`, `f̄` with
  the same splitting is a datum for `y'`, and `map_levelCocycle` identifies the two cocycles.
