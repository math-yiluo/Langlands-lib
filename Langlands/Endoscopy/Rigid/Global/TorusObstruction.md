# The sum obstruction for rigid classes of tori

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.7, Corollary 3.7.4 (p. 47), describes
the image of localization using the bottom row of the torus diagram.
`torusObstruction` takes a finitely supported family of local rigid
classes and applies the inverse local Tate–Nakayama isomorphisms, with
the completion comparisons. It projects these cocharacter classes to
$\bar Y/IY$ and adds them, obtaining an element of $(\bar Y/IY)_{\rm tor}$.
`torusObstruction_sumEquiv` computes this on the direct sum of local
isomorphisms.

For any objectwise family $I$ of global isomorphisms, `TorusFamily.total`
transports the family of orbit sums using $I^{-1}$ at the source and the
local isomorphisms at the target. This homomorphism always has zero
composite with `torusObstruction` by `PlaceSystem.sumMap_localizations`.
Under `CocharacterExactStatement` its image is the full kernel. Indeed,
pull a local family back through `torusSumEquiv`. The obstruction vanishes
exactly when the resulting cocharacter family has zero sum. Apply
`torus_localizations_iff` and transport the global preimage through $I$.
Conversely a global preimage pulls back through $I^{-1}$.

Under `I.Localizes`, `TorusFamily.Localizes.total_apply` proves that the
coordinates of this homomorphism are exactly the cohomological
localizations for the chosen localizing maps. Thus every global class has
only finitely many nontrivial localizations (`finite_support`). Under the
additional exactness hypothesis `image_iff` identifies vanishing of the
obstruction with the existence of a single global rigid class having all
the prescribed localizations. The existence of the global isomorphisms
with the localization property is a hypothesis throughout this last step.
