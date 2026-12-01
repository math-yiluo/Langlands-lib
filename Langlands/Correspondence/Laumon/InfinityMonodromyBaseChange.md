# The local monodromy at `∞` under a finite extension of the constants

Lean module: `Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange`
(namespace `Langlands.Henniart.Laumon`).

## Setting

`k` and `k₁` are finite fields with `[Algebra k k₁]`, `ℓ` is a prime different from the
characteristic of `k` (hence of `k₁`), and `K ∈ Dᵇc(A)⟦ℚ̄_ℓ⟧` is a bounded constructible complex
on the affine line `A = (fourierLine k).left`, with pullback
`K_{k₁} = fourierBaseChange k ℓ k₁ K` to `A_{k₁}` along `fourierLineBaseChange k k₁`.
`infinityMonodromy k ℓ K n` (module `Langlands.Correspondence.Laumon.FourierRanks`) is the
monodromy representation of the lisse sheaf `infinityEndSheaf k ℓ K n`, the pullback of `𝓗ⁿK`
to the punctured trait `η_∞ = Spec (endField k)` at `∞`, computed with the separable generic
closure `endGenericClosure k` and restricted along
`completionRestriction k : Gal(k((t))^sep / k((t))) →* Gal(endGenericClosure k / endField k)`,
`t = 1/x`. The maps `laurentSepClosureEquiv k k₁` and `laurentGaloisMap k k₁` are those of
`Langlands.Correspondence.Laumon.LaurentConstantExtension`.

## Main result

`nonempty_equiv_infinityMonodromy_baseChange k ℓ k₁ K n`: there is an equivalence of
representations of `Gal(k₁((t))^sep / k₁((t)))`

```
infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n
  ≃ (infinityMonodromy k ℓ K n).restrict (laurentGaloisMap k k₁).
```

In words: the pullback of `𝓗ⁿK` to `A_{k₁}` has as local monodromy at `∞` the restriction of the
local monodromy of `𝓗ⁿK` to the open subgroup `Gal(k₁((1/x))^sep / k₁((1/x)))`, embedded by
`laurentGaloisMap k k₁`. This comparison is a consequence proved in this module. Its source
context is Laumon (2.1.1), p. 151, which introduces the Galois group `G` of a henselian trait,
the exact sequence `1 → I → G → Gal(k̄ / k) → 1` with the inertia group `I`, and the filtration
of `I` by ramification, and Laumon's Remarque (2.1.2.1), p. 152, which identifies sheaves on the
generic point of the trait with `G`-modules through the fibre functor at a geometric generic
point.

## Further definitions and results

- `galoisRestrictAlong j ι hι : Gal(Ω₁ / K₁) →* Gal(Ω / K)`: for a ring map `j : K → K₁`, a
  separable closure `Ω` of `K` and a ring map `ι : Ω → Ω₁` over `j`, an automorphism of `Ω₁`
  over `K₁` is an automorphism over `K` and preserves the normal extension `ι(Ω)` of `K`
  (Mathlib's `AlgEquiv.restrictNormalHom`). `galoisRestrictAlong_apply`:
  `ι (galoisRestrictAlong j ι hι τ a) = τ (ι a)`.
- `FiniteRepresentation.restrictRestrictCongr`: if `ψ₁ ∘ φ₁ = ψ₂ ∘ φ₂`, the restrictions of a
  representation `A` along `ψ₁` then `φ₁` and along `ψ₂` then `φ₂` are equivalent by the
  identity of the carrier of `A`.
- `laurentSepClosureEquiv_mem_endGenericClosure` and `laurentEndClosureMap k k₁ :
  endGenericClosure k →+* endGenericClosure k₁`: `laurentSepClosureEquiv k k₁` carries the
  separable closure of `endField k` into that of `endField k₁`, and extends `endFieldMap k k₁`
  there (`laurentEndClosureMap_algebraMap`).
- `laurentEndGaloisRestrict k k₁`, the restriction `galoisRestrictAlong` along
  `laurentEndClosureMap k k₁`, and `laurentEndGaloisRestrict_completionRestriction`:
  `laurentEndGaloisRestrict k k₁ (completionRestriction k₁ σ) =
  completionRestriction k (laurentGaloisMap k k₁ σ)`.
- `fourierLineBaseChangeOver k k₁`: `fourierLineBaseChange k k₁` as a morphism over `Spec k`
  from `restrictBase k k₁ (fourierLine k₁)` (module
  `Langlands.Correspondence.Laumon.StalkDimensionBaseChange`) to `fourierLine k`.
- `puncturedEndToLine_comp_fourierLineBaseChange`: for every end `e`, the square
  `puncturedEndToLine k₁ e ≫ fourierLineBaseChange k k₁ =
  Spec.map (endFieldMap k k₁) ≫ puncturedEndToLine k e` commutes.
- `infinityEndSheafBaseChangeIso`: an isomorphism of `ℓ`-adic sheaves on `η_∞` over `k₁`
  between `infinityEndSheaf k₁ ℓ K_{k₁} n` and the pullback of `infinityEndSheaf k ℓ K n` along
  `Spec.map (endFieldMap k k₁)`.
- `infinityEndLisseSheaf k ℓ K n`: `infinityEndSheaf k ℓ K n` as a lisse sheaf
  (`infinityEndLisse`), with `infinityEndLisseSheafBaseChangeIso` the corresponding isomorphism
  of lisse sheaves.
- `infinityMonodromy_eq_of_isAdicLisseSheaf`: when `infinityEndSheaf k ℓ K n` is lisse,
  `infinityMonodromy k ℓ K n` is the restriction along `completionRestriction k` of the field
  monodromy of that lisse sheaf. This is the first branch of the definition of
  `infinityMonodromy`.
- `fieldMonodromyEquivLaurentRestrict`: for a lisse sheaf `G` on `Spec (endField k)`, the field
  monodromy of its pullback along `Spec.map (endFieldMap k k₁)`, restricted along
  `completionRestriction k₁`, is equivalent to the field monodromy of `G` restricted along
  `completionRestriction k` and then along `laurentGaloisMap k k₁`.

## Proof (as implemented)

1. **The embedding of separable generic closures.** For `x` separable over `endField k`, the
   image `e x` under `e = laurentSepClosureEquiv k k₁` is a root of the image under
   `endFieldMap k k₁` of the minimal polynomial of `x`, because `e` extends
   `laurentSeriesMap k k₁` (`laurentSepClosureEquiv_algebraMap`) and `endFieldMap k k₁` is the
   restriction of `laurentSeriesMap k k₁`. The image of a separable polynomial is separable and
   the minimal polynomial of `e x` divides it, so `e x` lies in `endGenericClosure k₁`.
2. **Compatibility of the restrictions.** Both sides of
   `laurentEndGaloisRestrict_completionRestriction` are automorphisms of `endGenericClosure k`;
   after applying the injective map `e` to the value at `x`, both become `σ (e x)`, by
   `galoisRestrictAlong_apply`, the description of `completionRestriction` as restriction
   (`AlgEquiv.restrictNormalHom_apply`) and `laurentSepClosureEquiv_laurentGaloisMap`.
3. **The square of schemes.** `puncturedEndToLine k e` factors through the open immersion of
   `gmOpen k` as `puncturedEndToGm k e`, and `fourierLineBaseChange k k₁` equals the Library's
   `lineBaseChange k k₁` (both are `AffineSpace.map` of `Spec k₁ → Spec k`). The square follows
   from `gmBaseChange_ι` and `puncturedEndToGm_comp_gmBaseChange` (module
   `Langlands.Correspondence.Laumon.EndFieldBaseChange`).
4. **The sheaves.** `infinityEndSheaf k₁ ℓ K_{k₁} n` is the pullback along
   `puncturedEndToLine k₁ ∞` of `𝓗ⁿ(K_{k₁})`. Since `K_{k₁}` is the derived pullback of `K`
   along `fourierLineBaseChangeOver k k₁`, `curveCohomologySheafUpperStarIso` (module
   `Langlands.Correspondence.Laumon.CohomologySheafRestriction`, applied over `Spec k` with
   `char k` prime) identifies `𝓗ⁿ(K_{k₁})` with the pullback of `𝓗ⁿK` along the base change of
   the line. The square of step 3 and weil-conjectures' `ProEtale.adicUpperStarCompIso` then
   give `infinityEndSheafBaseChangeIso`; the full faithfulness of the inclusion of lisse
   sheaves gives `infinityEndLisseSheafBaseChangeIso`.
5. **The field monodromy.** `fieldMonodromyEquivRestrict` (module
   `Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange`), applied to
   `j = endFieldMap k k₁`, `ι = laurentEndClosureMap k k₁` and
   `res = laurentEndGaloisRestrict k k₁`, identifies the field monodromy of the pullback of `G`
   with the restriction along `res` of the field monodromy of `G`. Restricting along
   `completionRestriction k₁` (`FiniteRepresentation.Equiv.restrict`) and using step 2 through
   `FiniteRepresentation.restrictRestrictCongr` gives `fieldMonodromyEquivLaurentRestrict`.
6. **The main result.** Both `infinityEndSheaf k ℓ K n` and
   `infinityEndSheaf k₁ ℓ K_{k₁} n` are lisse by `infinityEndLisse` (for `k₁`, with
   `char k₁ = char k`, Mathlib's `Algebra.ringChar_eq`), so both monodromies are given by
   `infinityMonodromy_eq_of_isAdicLisseSheaf`. The field monodromy functor
   `fieldMonodromyFunctor` carries the isomorphism of step 4 to an equivalence
   (`FiniteRepresentation.equivOfIso`); restricted along `completionRestriction k₁` and
   composed with step 5 it is the required equivalence.

## Sources

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.1.1), p. 151 (Galois and inertia groups of a
henselian trait), and Remarque (2.1.2.1), p. 152 (sheaves on the generic point as `G`-modules).

## Dependencies

The module imports `Langlands.Correspondence.Laumon.LaurentConstantExtension`,
`Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange`,
`Langlands.Correspondence.Laumon.CohomologySheafRestriction`,
`Langlands.Correspondence.Laumon.StalkDimensionBaseChange` and
`Langlands.Correspondence.Laumon.InfinityEndLisseProof`.
