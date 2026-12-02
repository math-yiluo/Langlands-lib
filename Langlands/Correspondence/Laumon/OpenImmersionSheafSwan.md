# The Swan conductor along an open immersion

The module `Langlands.Correspondence.Laumon.OpenImmersionSheafSwan`, namespace
`Langlands.Henniart.Laumon`, proves `OpenImmersionSheafSwanStatement` (module
`Langlands.Correspondence.Laumon.AffineLineEulerPoincareInputs`) with the theorem
`openImmersionSheafSwan`. For a finite field `k`, a prime `ℓ ≠ char k`, a smooth integral curve
`X` over `k` (with the hypotheses of `LocalTermsStatement`), an open immersion `j : Y → X` of an
integral scheme, an `ℓ`-adic sheaf `F` on `X` and a closed point `y` of `Y`,

`sw_y(j^*F) = sw_{j(y)}(F)`,

with `sw = sheafSwan`. This is the locality of the Swan conductor of Laumon 1987, (2.2.1),
p. 155: the local terms at a point depend only on the restriction of the sheaf to the henselian
trait at the point, which `j` does not change.

## Declarations

| Declaration | Statement |
| --- | --- |
| `fieldMonodromySemilinearEquiv` | for field isomorphisms `τ₀ : K ≃ L` and `τ : Ω ≃ Ω_L` of separable closures over it, the monodromy of the pullback of a lisse sheaf `G` on `Spec K` along `Spec τ₀` is the monodromy of `G` restricted along `g ↦ τ⁻¹ ∘ g ∘ τ` |
| `integralClosureSemilinearEquiv`, `coe_integralClosureSemilinearEquiv` | an isomorphism `S ≃ V` over an isomorphism `R ≃ T` restricts to the integral closures of `R` in `S` and `T` in `V` |
| `openImmersionGaloisEquiv`, `openImmersionGaloisEquiv_apply` | conjugation by `σ = openImmersionSepClosureEquiv j`, `Gal(K(X)^sep/K(X)) ≃* Gal(K(Y)^sep/K(Y))` |
| `openImmersionSepClosureEquiv_algebraMap_sections` | `σ` is compatible with `Γ(X, j(W)) ≅ Γ(Y, W)` |
| `openImmersionIntegralClosureEquiv` | the induced isomorphism of the integral closures of `Γ(X, j(W))` in `K(X)^sep` and of `Γ(Y, W)` in `K(Y)^sep` |
| `openImmersionPlace`, `mem_openImmersionPlace_iff` | the place of `K(X)^sep` along `j` of a place `Q` of `K(Y)^sep`: the preimage of `Q` |
| `smul_openImmersionPlace` | `g • (place along j of Q)` is the place along `j` of `(conjugate of g) • Q` |
| `mem_stabilizer_openImmersionPlace_iff` | `g` stabilizes the place along `j` if and only if its conjugate stabilizes `Q` |
| `openImmersionSepClosureEquiv_mem_placeDecompositionField_iff` | `σ` maps the decomposition field of the place along `j` onto that of `Q` |
| `openImmersionDecompositionFieldEquiv`, `openImmersionDecompositionFieldEquiv_algebraMap` | the resulting isomorphism of decomposition fields, extending `K(X) ≃ K(Y)` |
| `openImmersionDecompositionMulEquiv`, `openImmersionDecompositionGaloisEquiv` | conjugation by `σ` between the decomposition groups, as a group isomorphism and as an isomorphism of topological groups |
| `PlaceCompletionDatum.openImmersion` | a completion datum at `Q` gives a completion datum at the place along `j` |
| `PointCompletionChoice.openImmersion` | a completion choice at `y` on `Y` gives a completion choice at `j(y)` on `X`, with the affine open `j(W)` |
| `henselianPoint_openImmersion` | the punctured henselian neighbourhoods at `Q` (followed by `j`) and at the place along `j` agree up to `Spec` of the isomorphism of decomposition fields |
| `completionSwan_openImmersion` | a completion datum at `Q` and its transport along `j` compute the same Swan conductor of `j^*F` and of `F` |
| `openImmersionSheafSwan` | `OpenImmersionSheafSwanStatement` |

## Transport of places and completion data

Write `σ : K(X)^sep ≃ K(Y)^sep` for `openImmersionSepClosureEquiv j`, which extends
`K(X) ≃ K(Y)` (module `Langlands.Correspondence.Laumon.OpenImmersionFunctionField`). Let `W` be
a nonempty open of `Y` and `Q` an ideal of the integral closure of `Γ(Y, W)` in `K(Y)^sep`. Since
`σ` is compatible with `Γ(X, j(W)) ≅ Γ(Y, W)` (`appIso_hom_germToFunctionField`), it restricts
to an isomorphism of integral closures, and the place along `j` is the preimage of `Q` under it.

The Galois group acts on ideals of the integral closure by pointwise action. Unfolding the
pointwise action (`Ideal.mem_pointwise_smul_iff_inv_smul_mem`) gives `smul_openImmersionPlace`;
since the isomorphism of integral closures is surjective, `Ideal.comap` along it is injective,
and the stabilizers correspond (`mem_stabilizer_openImmersionPlace_iff`). The decomposition field
`placeDecompositionField` is the fixed field of the stabilizer, so `σ` carries the one of the
place along `j` onto the one of `Q`, and `semilinearRestrict` gives the isomorphism of
decomposition fields. Conjugation by `σ` (`semilinearAutCongr`) is an isomorphism of the
decomposition groups, and a homeomorphism (`semilinearGaloisHomeomorph`).

A completion datum `D` at `Q` (`PlaceCompletionDatum`) consists of a finite field `κ`, a dense
embedding `ι₀` of the decomposition field into `κ((t))`, its extension `ι` to separable closures,
an isomorphism `φ` from the absolute Galois group of `κ((t))` to the decomposition group, and
valuation conditions on the integral closure. Its transport keeps `κ`, precomposes `ι₀` with the
isomorphism of decomposition fields and `ι` with `σ`, and follows `φ` by the inverse
conjugation. Its conditions follow from those of `D` after rewriting `σ(σ⁻¹ x) = x`; density
holds because precomposition with a surjection does not change the range. For a completion choice at `y`
(`PointCompletionChoice`), the transported choice uses the affine open `j(W)`
(`IsAffineOpen.image_of_isOpenImmersion`), the place along `j` (maximal, as a preimage under a
surjective ring map) and the transported datum. The place lies above `j(y)` by
`IsAffineOpen.comap_primeIdealOf_appLE` applied to `j` and the affine opens `j(W)` and `W`.

## The Swan conductors agree

`completionSwan` is `ladicSwan` of the boundary monodromy at `Q`, the field monodromy of the
pullback of the sheaf to the punctured henselian neighbourhood `henselianPoint`, along `φ⁻¹`. By
`henselianPoint_ι`, `SpecMap_openImmersionFunctionFieldHom_fromSpecStalk` and the compatibility
of the isomorphism of decomposition fields with `K(X) ≃ K(Y)`, the henselian point at `Q`
followed by `j` is `Spec` of the isomorphism of decomposition fields followed by the henselian
point at the place along `j` (`henselianPoint_openImmersion`). So the pullback of `j^*F` to the
henselian point at `Q` is isomorphic to the pullback along `Spec` of this isomorphism of the
pullback of `F` to the henselian point along `j` (`adicUpperStarComp`, `adicUpperStarCompIso`).

`fieldMonodromySemilinearEquiv` computes the monodromy of such a pullback: with
`fieldMonodromyBaseChange` for the algebra map `Ω → Ω_L` given by `τ`, the stalk comparison
intertwines `τ⁻¹ ∘ g ∘ τ` with `g` (`fieldMonodromyBaseChange_commutes`). Hence the boundary
monodromy of `j^*F` at `Q` is equivalent to the boundary monodromy of `F` at the place along `j`
restricted along the conjugation of decomposition groups. `ladicSwan_eq_of_equiv` and
`ladicSwan_comp_mulEquiv` (restriction along a group isomorphism, with the transported `φ`) give
`completionSwan_openImmersion`.

## The theorem

The point `j(y)` is closed: its residue field embeds into that of `y`
(`Scheme.Hom.residueFieldMap`), which is finite. `Y` with `j ≫ X.hom` is a smooth curve over `k`,
so completion choices exist at `y` and at `j(y)` (`nonempty_pointCompletionChoice`).

- If `F` is lisse on a nonempty open `U` of `X`, then `j⁻¹(U)` is a nonempty open of `Y` (it
  contains the generic point of `Y`, which `j` maps to that of `X`, which lies in `U`), and `j^*F`
  is lisse on it. By `sheafSwan_eq_lissePointSwan` both sides are `lissePointSwan`, that is,
  `completionSwan` for chosen completion choices `c` at `y` and `c'` at `j(y)`. By
  `completionSwan_openImmersion` the left side is `completionSwan` for the transported choice
  `c.openImmersion j` at `j(y)`, and the independence of the completion choice on `X`
  (`completionSwanIndependence`) identifies it with the value for `c'`.
- Otherwise both sides are `0`. The right side is `0` by the definition of `sheafSwan`. If `j^*F`
  were lisse on a nonempty open `V` of `Y`, then `F` would be lisse on the nonempty open `j(V)` of
  `X`: its pullback along `j(V) → X` is the pullback along the isomorphism `V ≅ j(V)`
  (`Scheme.Hom.isoImage`) of a lisse sheaf, and lisse sheaves descend along isomorphisms
  (`IsAdicLisseSheaf.of_upperStar_of_isIso`). So the left side is `0` too.
