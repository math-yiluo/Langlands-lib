# Projection to one central translate at a finite place

The lemma `UnipotentLocalization.unipotentLocalization_of` derives the four
conjuncts of `UnipotentLocalizationStatement` from the following results.

- `WeylGeometryStatement` supplies continuity of the coefficients of the generalized
  Weyl polynomial. `WeylConstancyStatement` gives equality of Weyl polynomials of
  geometrically conjugate points, also across components.
- `TranslateFinitenessStatement` applies to every component index `j` of `G_S`
  and every compact set of `G_{S,j}`.
- `SeparationAt Q Z v` collects the instances of `StableCentralSeparationStatement`
  at the finite place `v` for pairs of central points distinct modulo the local torus.

Throughout, `w = ⟨inr v, hv⟩` and `τ y = Q.classTranslate T hT y`.

## Weyl cutoffs

`localCoeffs G v x` is the coefficient sequence of the Weyl polynomial of the tagged
local point `x`, transported to the completion by `AtPlace.equiv`. By
`WeylConstancyStatement` and `weylPolynomial_mul_central`, it takes the same value at
`x` and `y` whenever `x` is geometrically conjugate to `t y` for a point `t` of the
central torus (`localCoeffs_eq`). By `WeylGeometryStatement` it is continuous on every
component. So the preimage of a clopen set of coefficient sequences is a
`GlobalCentralTorus.StableClopen` set, and `StableCutoffs` gives `WeylCutoffs`
(`weylCutoffs_of_stableCutoffs`).

## Fibre kernels

Keep the family of forms of `StableOrbitalKernels`. For a form supported over a set `A`
of mutually stably conjugate points, take the Weyl coefficients of one point of `A`.
By `localCoeffs_eq` every point of `A` has them, so a test whose support misses that
coefficient fibre misses `A`. For empty `A` the form vanishes on every test
and we take the zero coefficient sequence
(`stableFibreKernels_of_stableOrbitalKernels`).

## Finitely many classes

`unipotentTranslates Z S` is the set of points `⟨j, e(t) u⟩` with `t` a point of the
central torus and `u` unipotent at every place of `S`. Every invariant form `α` in
`Γunip` and every endoscopic form `β` in `ΔEunip` vanishes on tests whose support misses
this set (`invariant_unipotentSupported`, `endoscopic_unipotentSupported`). The first
uses the support condition of the distribution basis together with
`isIdentityClass_iff_mem_range`. The second follows from it. An endoscopic form of a
unipotent part `p` lies in the space `D.U p`, which is spanned by the invariant forms of
the same part (`DistributionBasis.mem_Γunip_iff_part`), and the property passes to spans
(`unipotentSupported_of_mem_span`).

If a point `p` lies in the support of the translate `τ y g`, then its translate by the
representative of `y` lies in the support of `g` (`support_translate`). Given `f`,
`CompactModTorus` covers its support, modulo the torus, by a compact set meeting
finitely many components. `TranslateFinitenessStatement` gives, for each such
component, a finite list of central points. Every bounded rational central point
whose translated unipotent set meets that compact set agrees modulo the torus with
one of the listed points. Each listed point determines at most one class modulo the torus kernel
(`agreeingClasses_subsingleton`, from `mem_torusKernel_of_eq`). The finite union `s`
has the required property for every `g` whose support lies in that of `f`
(`exists_finset_disjoint`).

## One cutoff isolating the class `z`

*Separating sets.* The finite completion is totally separated. Thus distinct values
`φ(i, z)` and `φ(i, y)` of the function in `StableCentralSeparationStatement` can be
separated by a clopen set `B` containing only the first of the two
(`exists_isClopen_separating`). Its preimage under `φ` is stable and clopen on each
component. For every central point `c`, torus point `t` and unipotent point `u`,
the value `φ(k, c e(t) u)` equals `φ(i, c)`. Indeed, `embed_mul_comm` moves `e(t)`
to the front, where stability removes it. Unipotent invariance removes `u`. Finally
the images of `c` in the two components are geometrically conjugate
(`geometricallyConjugate_onPoints`), so stability identifies the resulting values.
This proves the two inclusions required by `exists_stable_separating`.

*The hypothesis of the separation statement.* Let `y ≠ z` be classes with
representatives `y'` and `z'`. Suppose that at some component `i` the images of
`y'` and `z'` at `v` differ by a point of the torus. Then `z'⁻¹ y'` maps into the torus
at one component at one place. By `mem_torusKernel_of_atComponent`, which uses
`exists_global_of_atComponent`, `GlobalKGroup.onto` and
`GlobalCentralTorus.rationalAt_mem_range_iff`, it then lies in the torus kernel, so
`y = z`. When the local index type is empty, the empty set works.
For every `y` the lemma `exists_stableClopen_pair` gives a stable clopen set
`U y` containing `centralUnipotent Q Z (inr v) z'` and, if `y ≠ z`, disjoint from
`centralUnipotent Q Z (inr v) y'`.

*The cutoff.* `exists_cutoff` takes `U₀ = ⋂_{y ∈ s} U y`, which is stable clopen
(`stableClopen_biInter`). Then `g` is the indicator of `cutSet Z S w U₀` times `f`.
It lies in `T.space` by `StableCutoffs`. Put `h = f - g`, the indicator of the
complement times `f`. Both cut sets are closed (`isClopen_cutSet`), so the supports of
`g` and `h` lie in that of `f` and over `U₀` and its complement, respectively
(`support_indicator_subset`). The tagged point at `w` of the translate of a point of
`unipotentTranslates` by `y'` lies in `centralUnipotent Q Z (inr v) y'`
(`tagged_translate_mem`). This gives three cases for a unipotent form `L`.

- If `y ∉ s`, both `L (τ y g)` and `L (τ y f)` vanish by conjunct 3.
- If `y ∈ s` and `y ≠ z`, the support of `τ y g` misses `unipotentTranslates`, so
  `L (τ y g) = 0`.
- If `y = z ∈ s`, the support of `τ z h` misses `unipotentTranslates`, so
  `L (τ z g) = L (τ z f)` by linearity.

*Stable nullity.* Each form of `StableOrbitalKernels` is supported over a set `A` of
mutually stably conjugate points. Since `U₀` is stable, `A` lies entirely over `U₀` or
entirely over its complement. In the first case the form kills `h`, so its value at `g`
equals its value at `f`, which is `0`. In the second case it kills `g` directly.

`unipotentLocalization_of` assembles the four conjuncts. The theorem
`unipotentLocalization` applies it with `weylGeometry`, `weylConstancy` and
`translateFiniteness F G Q Z S`. It obtains `SeparationAt Q Z v` by applying
`stableCentralSeparation` over the completion at `v` to the local multiple
group, its centre and the local central torus.
