# The Fourier kernel `Lψ(a x)` on the punctured end trait at `∞`

Let `k` be a finite field with `q` elements, `x` the coordinate of the affine line `𝔸¹_k` and
`t = 1/x` the coordinate at `∞`. The punctured henselian trait at `∞` is
`η_∞ = puncturedEnd k .infinity`, the spectrum of the end field `endField k` (the separable closure of
`k(t)` in `k((t))`; it is countable for finite `k`, and `k((t))` is its completion), with
separable closure `endGenericClosure k`. On `η_∞` the function `a x` is the element `a t⁻¹` of
the end field, whose image in the completion `k((t))` is the Laurent series `a/t`, and the
pullback of the Fourier kernel `Lψ(a x)` to `η_∞` is the pullback of the Artin–Schreier sheaf
`L_ψ` along the point `a t⁻¹` of `𝔸¹_k`. This module proves these
facts in the form in which the module `Langlands.Correspondence.Laumon.InfinityKernelMonodromy`
uses them to compute the local monodromy at `∞` of `Lψ(a x)` (Laumon (1987), Exemple (2.1.2.8)
and the proof of (2.3.1.1)). All declarations are in the namespace `Langlands.Henniart.Laumon`.

## Points of the affine line over a ring

Variables: `k` a field, `R`, `R'` commutative rings in the same universe, `φ : k →+* R`, `r ∈ R`.

- `lineSpecPoint k φ r : Spec R ⟶ 𝔸¹_k` (definition): the point with coordinate `r`, lying over
  `Spec k` through `Spec φ`; it is `AffineSpace.homOfVector` of `Spec φ` and the global section
  `r` of `Spec R` (read through `Scheme.ΓSpecIso`).
- `specMap_appTop_ΓSpecIso_inv_apply`: for `g : R →+* R'`, `Spec g` sends the global section `x`
  of `Spec R` to the global section `g x` of `Spec R'` (naturality of `Scheme.ΓSpecIso`).
- `lineSpecPoint_over`, `lineSpecPoint_appTop_coord`: the point lies over `Spec φ` and pulls the
  coordinate back to `r`.
- `eq_lineSpecPoint`: a morphism `Spec R ⟶ 𝔸¹_k` over `Spec φ` that pulls the coordinate back to
  `r` is `lineSpecPoint k φ r` (`AffineSpace.hom_ext`).
- `specMap_comp_lineSpecPoint`: `Spec g ≫ lineSpecPoint k φ r = lineSpecPoint k (g ∘ φ) (g r)`.
- `lineSpecPoint_comp_artinSchreierMap`: the map `u ↦ u^m − u`
  (`AffineSpace.artinSchreierMap`) sends the point `r` to the point `r^m − r`.
- `lineSpecPoint_comp_artinSchreierTranslation`: the translation `u ↦ u + c`
  (`Etale.artinSchreierTranslation k c`) sends the point `r` to the point `r + φ c`.

The last four are proved with `eq_lineSpecPoint`, by computing the structure morphism and the
pulled-back coordinate.

## The function `a x` at `∞`

- `endFieldConstants k : k →+* endField k` (abbreviation): the constants of the end field.
- `puncturedEndToLine_comp_homOfVector_linearFunction`: the composite of
  `puncturedEndToLine k .infinity : η_∞ ⟶ 𝔸¹_k` with the map `x ↦ a x` of `𝔸¹_k` is the point
  `lineSpecPoint k (endFieldConstants k) (a · t⁻¹)`, where `t⁻¹ = endLineCoordinate k .infinity`
  is the image of `x`. Proof: `eq_lineSpecPoint`, with `puncturedEndToLine_comp_over` and
  `puncturedEndToLine_appTop_coord`.
- `coe_endFieldConstants_mul_endLineCoordinate`: in `LaurentSeries k`, the element `a · t⁻¹` is
  `HahnSeries.single (-1) a`, the Laurent series `a/t`.
- `exists_endGenericClosure_artinSchreierRoot` (`k` finite): there is `u₀ ∈ endGenericClosure k`
  with `u₀^q − u₀ = a t⁻¹`, and every `τ ∈ Gal(k((t))^sep/k((t)))` satisfies
  `completionRestriction k τ u₀ = u₀ + a_τ`, where `a_τ = artinSchreierTranslation k k a τ`.
  Proof: `endGenericClosure k` is separably closed, so `Langlands.FieldTheory.exists_pow_card_sub_eq`
  gives the root `u₀`. In `SeparableClosure (LaurentSeries k)`, `u₀` is a root of
  `u^q − u = a/t` by the previous lemma, so `apply_eq_add_artinSchreierTranslation` gives
  `τ u₀ = u₀ + a_τ`; `completionRestriction k τ` is the restriction of `τ` to
  `endGenericClosure k` (`AlgEquiv.restrictNormal_commutes`).

## The condensed model of `Lψ(a x)` on `η_∞`

Variables: `k` finite, `ℓ` a prime different from the characteristic of `k`,
`ψ : k → ℚ̄_ℓ` an additive character, `a ∈ k`, `Λ = Profinite.padicAlgClRingObj ℓ`, and
`adicSheafEquivCondensedMod ℓ X` the equivalence between adic sheaves on `X` and their condensed
models over `Λ`.

- `nonempty_curveCohomologySheaf_fourierFibreKernel_iso`: the condensed model of the cohomology
  sheaf `𝓗⁰` of `fourierFibreKernel k ℓ ψ a` on `𝔸¹_k` is isomorphic to the pullback of
  `condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)` along `x ↦ a x`. Proof:
  `nonempty_fourierFibreKernel_obj_iso` (module `FourierFibreProof`) identifies the kernel with
  that pullback in degree `0`; take `𝓗⁰` (`DerivedCategory.singleFunctorCompHomologyFunctorIso`)
  and the counit of `adicSheafEquivCondensedMod`.
- `nonempty_upperStar_comp_obj_iso`: `f^* g^* M ≅ (f ≫ g)^* M` for condensed module objects
  over `Λ` (`CondensedRing.upperStarComp`), stated for arbitrary morphisms `f`, `g`.
- `nonempty_infinityEndSheaf_iso_upperStar`: for a complex `K` on `𝔸¹_k`, the condensed model of
  `infinityEndSheaf k ℓ K 0` (the pullback of `𝓗⁰K` to `η_∞`) is the pullback along
  `puncturedEndToLine k .infinity` of the condensed model of `𝓗⁰K`
  (`adicUpperStarCompCondensedModIso`).
- `nonempty_infinityEndSheaf_iso_upperStar_comp`: if the condensed model of `𝓗⁰K` is a pullback
  `g^* M`, then that of `infinityEndSheaf k ℓ K 0` is `(puncturedEndToLine k .infinity ≫ g)^* M`.
- `nonempty_infinityEndSheaf_fourierFibreKernel_iso`: the condensed model of
  `infinityEndSheaf k ℓ (fourierFibreKernel k ℓ ψ a) 0` is isomorphic to the pullback of
  `condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)` along
  `puncturedEndToLine k .infinity ≫ (x ↦ a x)`, which is the point `a t⁻¹` by
  `puncturedEndToLine_comp_homOfVector_linearFunction`.

The isomorphisms of the last three lemmas are stated on the scheme `puncturedEnd k .infinity`
itself rather than on `Spec (endField k)`. The two are equal by unfolding, but the instance
`IsDomain k` inside the field structure of `endField k` is a different proof term in the two
expressions, and comparing the large terms built over them exhausts the kernel; the module
`InfinityKernelMonodromy` transports along this equality in a lemma over a variable scheme.

## Instances

The global weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal` (a monoidal
structure on abelian sheaves) and `WeilConjectures.CompletedCoefficientPushforward.hasDerived`
are removed in this module, as in the statement module
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties`, so that the six operations
elaborate with the instances they are stated with.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, Exemple (2.1.2.8), p. 154,
  and the proof of Proposition (2.3.1.1), pp. 158–159: at `∞`, with `t = 1/x`, the sheaf
  `Lψ(a x)` is described by the Artin–Schreier equation `u^q − u = a/t` for every `a ∈ k`; for
  `a ≠ 0` the function `a x = a/t` has a pole of order one, and for `a = 0` it is zero and the
  sheaf is constant.
- The six operations on condensed models, `adicSheafEquivCondensedMod` and
  `adicUpperStarCompCondensedModIso` are from the weil-conjectures library.
