# The closed-immersion comparison from the analytic Nullstellensatz

The main theorem is `closedImmersionModuleDirectImageComparison_of_vanishingGerms`. It derives
`ClosedImmersionModuleDirectImageComparisonStatement` from
`ClosedImmersionVanishingGermsStatement`. The first statement says the degree-zero direct-image
comparison `(i_* F)ᵃⁿ ⟶ iᵃⁿ_* Fᵃⁿ` is invertible for a closed immersion `i : X ⟶ P` with
`X` reduced and `P` locally of finite type over `ℂ`. The second is the analytic Nullstellensatz
of Serre, GAGA, n° 6, Proposition 4. Serre proves the closed-immersion comparison in GAGA,
n° 10, Proposition 11 (printed p. 18, PDF p. 19), stalk by stalk: with `A`, `A' = A/a` the
algebraic and `B`, `B'` the analytic local rings of `P` and of the subvariety at a point and
`E` the stalk of the module, n° 6, Proposition 4 gives `B' = B/aB = B ⊗_A A'`, and associativity
of tensor products identifies `E ⊗_{A'} B'` with `E ⊗_A B`. The Lean proof below replaces this
stalkwise tensor-product calculation by a criterion for the mate of the analytification square
(`isIso_complexModuleDirectImageComparison_app`). It needs two invertible maps: the counit
`i^* i_* F ⟶ F` of inverse and direct image along the scheme morphism `i`, and the unit
`(i_* F)ᵃⁿ ⟶ iᵃⁿ_* (iᵃⁿ)^* (i_* F)ᵃⁿ` of inverse and direct image along the map of complex
points `iᵃⁿ` (`complexModulePullbackPushforwardAdjunction i`), evaluated at `(i_* F)ᵃⁿ`. Both
come from the essential-image criterion for direct images along closed quotient morphisms of
ringed spaces (Stacks, Tag 08KS). It
proves invertibility for every module `F` on `X`. The coherence hypothesis of the statement is
not used.

## Annihilators and analytification

`complexAnalytification_smul_eq_zero`: let `N` be a module on `P`, and let `b` be a regular
function on a Zariski open `U` whose restrictions annihilate the sections of `N` over every
open inside `U`. Then the analytification of `b`, restricted to any open `V` of complex points
inside the complex points of `U`, annihilates the sections of `Nᵃⁿ` over `V`.

Proof. Restrict to the slice sites over `U` and over its complex points. `pullbackOverOpensIso`
(`PullbackOverOpens`) identifies the restriction of `Nᵃⁿ` with the inverse image of the
restriction of `N` along `ringMapOverOpens`. Over the slice, `b` is a section over the terminal
object. By hypothesis, multiplication by `b` on the restriction of `N` is zero
(`smulEnd_eq_zero_iff`). Inverse image carries it to multiplication by the analytification of
`b` (`pullback_smulEnd_eq_zero`). The compatibility `hab` is `complexLocalValue_res`. So
multiplication by the analytification of `b` is zero on `Nᵃⁿ` over the slice
(`smulEnd_eq_zero_of_iso`), which is the claim. Two helper results are used:
`isRightAdjoint_pushforward_ringMapOverOpens` provides the left adjoint of direct image over
the slices, and the commutativity of the rings of sections comes from that of regular and of
holomorphic functions.

`sheafOfModules_eq_zero_of_locally`: a section of a sheaf of modules on a topological space is
zero if its restrictions to a neighbourhood of each point vanish. This is the sheaf condition
of the underlying sheaf of abelian groups (`TopCat.Sheaf.eq_of_locally_eq'`).

## Vanishing germs annihilate the analytification

`complexAnalytification_smul_eq_zero_of_vanishingGerms` assumes
`ClosedImmersionVanishingGermsStatement` and considers a closed immersion `i : X ⟶ P` with `X`
reduced and `P` locally of finite type. Let `N` be a module on `P` annihilated by every regular
function whose image in the functions on `X` is zero. Let `a` be a holomorphic function on an
open `V` of complex points of `P` that vanishes at the complex points of `X`. Then `a`
annihilates every section `m` of `Nᵃⁿ` over `V`.

Proof. By `sheafOfModules_eq_zero_of_locally` it suffices to show that `a • m` vanishes near
each point `y` of `V`. Near `y`, `a` agrees with a germ `g` complex analytic at `y`, and `g`
vanishes at the complex points of `X` near `y`. The Nullstellensatz writes `g` near `y` as
`∑ g_k · b_k`, with:

- `g_k` complex analytic at `y`;
- `b_k` regular on a Zariski open `U ∋ y` with image zero on `X`.

Choose an open `W ∋ y` inside `V` and the complex points of `U` on which three things hold:
this expression is valid, `a = g`, and every `g_k` is complex analytic. Then on `W`, `a` is
`∑ g_k · bₖᵃⁿ` as holomorphic functions. Each `bₖᵃⁿ` annihilates the sections of `Nᵃⁿ` over
`W`, by `complexAnalytification_smul_eq_zero`. Its hypothesis holds because the restrictions
of `b_k` still have image zero on `X`, by naturality of the comorphism of `i`. Hence the
restriction of `a • m` to `W` is zero.

## The comparison

`closedImmersionModuleDirectImageComparison_of_vanishingGerms` uses the criterion
`isIso_complexModuleDirectImageComparison_app` (`ComplexModuleDirectImageUnit`). That
criterion needs two isomorphisms.

- The counit `i^* i_* F ⟶ F` is invertible because `i_*` is fully faithful
  (`Stacks.ClosedImmersion.full_pushforward` and `Stacks.ClosedImmersion.faithful_pushforward`,
  Stacks, Tag 08KS) and Mathlib's `Adjunction.counit_isIso_of_R_fully_faithful`.
- The unit at `(i_* F)ᵃⁿ` of inverse and direct image along the complex points of `i`.
  Direct image along the complex points is fully faithful
  (`fullyFaithfulComplexModulePushforward`). So by Mathlib's
  `Adjunction.isIso_unit_app_iff_mem_essImage`, the unit is invertible when `(i_* F)ᵃⁿ` lies in
  the essential image. Tag 08KS characterizes that essential image for the closed quotient
  `complexClosedQuotient i` (`ClosedQuotientMorphismOfRingedSpaces.modulePushforward_essImage_iff`):
  it consists of the modules annihilated by the holomorphic functions whose pullback to the
  complex points of `X` is zero. The module `i_* F` is annihilated by the regular functions with
  image zero on `X` (`Stacks.ClosedImmersion.pushforward_essImage_iff`). So
  `complexAnalytification_smul_eq_zero_of_vanishingGerms` gives the required annihilation.

## References

- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  n° 6, Proposition 4 and n° 10, Proposition 11.
- [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
