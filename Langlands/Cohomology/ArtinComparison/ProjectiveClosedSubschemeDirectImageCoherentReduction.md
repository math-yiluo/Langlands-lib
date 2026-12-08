# Restriction and coherence of holomorphic direct images

`complexModulePushforwardOverIso` identifies the restriction of a holomorphic direct
image over an open `U` with the direct image on the restricted sites. On any open over
`U` the two modules have the same sections over its inverse image, with the same map of
scalars. In Lean this is the identity isomorphism.

## Reduction to the structure sheaf

`isCoherent_complexModulePushforward_of_unit` concerns a closed immersion of complex
schemes. It assumes that the direct image of the holomorphic structure sheaf of the
source is coherent as a module over the holomorphic functions on the target. It then
proves that the direct image of any finite locally free holomorphic module on the
source is coherent.

At a point in the image, the embedding topology lets us choose `U`
whose inverse image is an open trivializing the module. Direct image and restriction
preserve finite coproducts, so over `U` the direct image is isomorphic to the
restriction of a finite coproduct of copies of the direct image of the structure
sheaf. This coproduct is coherent.

At a point outside the image, its open complement gives a restriction with zero
sections. Indeed, the inverse image of each open in the complement is empty, and
the sheaf condition gives a terminal group of sections over the empty open. This
restriction is isomorphic to the restriction of the coherent zero module.

These opens cover the target. On each open the isomorphism to a restriction of a
coherent sheaf supplies both a monomorphism into that restriction and finite type.
`Stacks.SheafOfModules.isCoherent_of_coversTop_of_mono` then proves coherence on the
target.

## Reduction to Oka coherence and the analytic Nullstellensatz

`projectiveClosedSubschemeDirectImageCoherent_of_oka_of_vanishingGerms` proves
`ProjectiveClosedSubschemeDirectImageCoherentStatement` assuming coherence of the
holomorphic structure sheaf on each complex projective space and
`ClosedImmersionVanishingGermsStatement`. For a reduced closed subscheme `X` of
projective space `P`, the latter assumption supplies the direct-image comparison.
On the algebraic side, `i_* 𝒪_X` is a coherent quotient of `𝒪_P` and the kernel of
the quotient is of finite type. Analytification is a pullback and preserves finite
type and cokernels. The kernel of the analytified quotient is thus a quotient of the
analytified algebraic kernel and is of finite type. It is coherent as a finite type
submodule of the coherent holomorphic structure sheaf. The analytified quotient is
then coherent by closure under cokernels. Comparing direct images and applying the
finite locally free reduction gives the result.

The analytic hypotheses come from Serre's GAGA, n° 3, Proposition 1(a), and n° 6,
Proposition 4. In n° 15, Serre uses coherence of extension by zero to apply the
projective case to a closed subvariety.
[Serre, *Géométrie algébrique et géométrie analytique*, 1956](https://numdam.org/articles/10.5802/aif.59/)
