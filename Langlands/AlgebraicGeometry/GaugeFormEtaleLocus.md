# The Jacobian criterion for local generators of top differential lines

Module `Langlands.AlgebraicGeometry.GaugeFormEtaleLocus`, namespace
`Langlands.AlgebraicGeometry`.

## Declarations

- `topExteriorEquiv b`: for a commutative ring `R`, an `R`-module `M` and a basis `b` of `M`
  indexed by `Fin n`, the `R`-linear equivalence `⋀[R]^n M ≃ₗ[R] R` whose forward map is the
  linear map induced by the alternating map `b.det` (Mathlib's
  `exteriorPower.alternatingMapLinearEquiv b.det`) and whose inverse is `r ↦ r • (b 0 ∧ ⋯ ∧
  b (n - 1))`, where the exterior product is `exteriorPower.ιMulti R n b`.
- `topExteriorEquiv_apply_ιMulti b v`: `topExteriorEquiv b` sends the exterior product
  `exteriorPower.ιMulti R n v` of a family `v : Fin n → M` to `b.det v`.
- `topExteriorEquiv_symm_apply b r`: `(topExteriorEquiv b).symm r = r • exteriorPower.ιMulti R n b`.
- `isUnit_iff_formallyEtale_of_gaugePullback bA bB hA hB hc`: let `R → A → B` be a tower of
  commutative rings with `B` formally smooth over `R`, and let the `B`-modules
  `B ⊗[A] Ω[A⁄R]` and `Ω[B⁄R]` have bases `bA` and `bB` indexed by `Fin n`. Let `ωA` and `ωB`
  be elements spanning the `n`th exterior powers of these two modules. If the `n`th exterior
  power of the canonical map `F : B ⊗[A] Ω[A⁄R] →ₗ[B] Ω[B⁄R]`
  (`KaehlerDifferential.mapBaseChange R A B`) sends `ωA` to `c • ωB`, then `c` is a unit if
  and only if `B` is formally étale over `A`.
- `mem_schemeEtaleLocus_iff_isUnit_of_gaugePullback f g x n`: let `f : X ⟶ Y` and
  `g : Y ⟶ S` be morphisms of schemes with `f` locally of finite presentation and `f ≫ g`
  smooth, and let `x` be a point of `X`. Put `R = 𝒪_{S,g(f(x))}`, `A = 𝒪_{Y,f(x)}` and
  `B = 𝒪_{X,x}`, with the algebra structures given by the stalk maps of `g`, `f` and `f ≫ g`.
  For bases, spanning elements `ωA`, `ωB` and an equation
  `(⋀ⁿ F) ωA = c • ωB` as in the previous item, `x` belongs to `schemeEtaleLocus f` if and
  only if `c` is a unit of `B`. In particular `ωA` and `ωB` can be the germs of local
  generators of the top relative differential lines of `Y` and `X` over `S`, the first one
  extended to the stalk of `X`.

## Proofs

*`topExteriorEquiv`.* The two maps are inverse to each other. On `R`, the composite sends
`r` to `r * b.det b = r` (`Basis.det_self`). On `⋀[R]^n M`, by the universal property of the
exterior power (`exteriorPower.linearMap_ext`) and `Basis.ext_alternating`, it suffices to
compare the two alternating maps on the families `b ∘ p` with `p : Fin n → Fin n` injective.
Such a `p` is a permutation `σ`, and both sides equal the sign of `σ` times the exterior
product of `b` (`AlternatingMap.map_perm`).

*`isUnit_iff_formallyEtale_of_gaugePullback`.* Let `eA = topExteriorEquiv bA` and
`eB = topExteriorEquiv bB`. The elements `eA ωA` and `eB ωB` of `B` are units, because `ωA`
and `ωB` span. The image under `⋀ⁿ F` of the exterior product of `bA` has coordinate
`eB (…) = det F`, the determinant of the matrix of `F` in the bases `bA` and `bB`
(`exteriorPower.map_apply_ιMulti`, `exteriorPower.alternatingMapLinearEquiv_apply_ιMulti`,
`Basis.det_apply`). Since `ωA` is `eA ωA` times the exterior product of `bA`, applying `eB` to
the equation `(⋀ⁿ F) ωA = c • ωB` gives `eA ωA * det F = c * eB ωB`. Hence `c` is a unit if
and only if `det F` is. If `det F` is a unit, `F` is bijective (`LinearEquiv.ofIsUnitDet`), and
`SmoothRelationGoodPoint.formallyEtale_of_bijective_mapBaseChange` (module
`Langlands.AlgebraicGeometry.SmoothRelationGoodPointEtale`) uses the formal smoothness of `B`
over `R` to conclude that `B` is formally étale over `A`. Conversely, if `B` is formally étale
over `A`, Mathlib's `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B` is a linear
equivalence with underlying map `F`, so `det F` is a unit (`LinearEquiv.isUnit_det`).

*`mem_schemeEtaleLocus_iff_isUnit_of_gaugePullback`.* The scalar tower `R → A → B` comes from
`Scheme.Hom.stalkMap_comp`. Since `f ≫ g` is smooth, its smooth locus is everything, so its
stalk map at `x` is formally smooth, that is, `B` is formally smooth over `R`. Membership of
`x` in `schemeEtaleLocus f` is formal étaleness of the stalk map `A → B`
(`mem_schemeEtaleLocus`, module `Langlands.AlgebraicGeometry.SchemeEtaleLocus`), and the
ring-level theorem applies.

## Provenance

Bosch, Lütkebohmert and Raynaud, *Néron Models* (Springer, 1990; literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`), §2.2, Corollary 10 (printed p. 41, PDF
p. 48), states: for an `S`-morphism `f : X ⟶ Y`, a point `x` of `X` with `X` smooth over `S`
at `x` and `Y` smooth over `S` at `f(x)`, the morphism `f` is étale at `x` if and only if the
canonical homomorphism `(f^*Ω¹_{Y/S})_x ⟶ (Ω¹_{X/S})_x` is bijective. The proof of §4.3,
Lemma 1 (printed pp. 104–105, PDF pp. 111–112), applies this criterion to top differential
forms: for a rational map `u` between two smooth models, the pullback of a generator of the
top differential forms of the target is `b` times a generator for the source, and `u` is
étale on its domain if and only if `b` is invertible. The generators there are a fixed
differential form `ω` of top degree on the generic fibre (a gauge form, in another
terminology) divided by powers of a uniformizer.

The two theorems are this criterion in that form. The canonical homomorphism is the map `F`
on stalks; its bijectivity is expressed as invertibility of its determinant, read off as the
coefficient `c` between chosen generators of the two top exterior powers. In place of the
smoothness of `Y` over `S` at `f(x)`, the theorems take the basis `bA` of `B ⊗[A] Ω[A⁄R]` as
a hypothesis; the generators and the equation defining `c` are hypotheses as well.

`topExteriorEquiv` is not taken from that book. It is the standard identification of the top
exterior power of a free module of rank `n` with the base ring by the determinant in a basis,
assembled here from Mathlib's `Basis.det` and `exteriorPower.alternatingMapLinearEquiv`; it
supplies the coordinates in which the coefficient `c` is compared with `det F`.
