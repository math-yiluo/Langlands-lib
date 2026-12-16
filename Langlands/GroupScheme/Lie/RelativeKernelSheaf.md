# The relative Lie kernel sheaf

For a group scheme `G` over `S` and any subcanonical Grothendieck topology
`J` on schemes, `relativeKernelSheaf G J` is a sheaf on the slice over `S`
with the induced topology. Its underlying presheaf is
`relativeKernelPresheaf G`, so its sections are actual kernel points on
split thickenings. This includes the Zariski topology used for localization.

## Construction

`infinitesimalFunctor` takes the absolute product with the spectrum of the
integral dual numbers. Let `p` be the projection of the corresponding
product over `S`. The canonical isomorphism from the pullback of `p` along
`T → S` to the product over `T` is natural by the two product projections.
Thus `infinitesimalFunctorIso` expresses the thickening functor as pullback
along `p` followed by composition with `p`, up to natural isomorphism.
Both functors are continuous for the induced slice topologies.

Subcanonicity on the slice gives the sheaf of points of `G`. Precomposition
by the thickening functor therefore gives a sheaf of **all** maps from the
thickening to `G` over `S`. `relativeKernelSubfunctor` imposes equality
to the identity on restriction to the zero section. This equality can be
checked on a covering sieve by naturality of the zero section and
separatedness of the original sheaf of points. `Subfunctor.isSheaf_iff`
then proves the sheaf condition on the kernel, and lifting the universe
preserves it.

## Origin

This is the sheaf construction for the kernel in
`Langlands.GroupScheme.Lie.RelativeKernelPresheaf`. It derives from the
slice topology and the product description of the thickening. The geometric
motivation is the relative Lie scheme in Ngô Bảo Châu, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §1.1 pp. 8–9,
§1.3.3 p. 11 and §2.1 p. 29.
