# Cocharacters of a torus over the integers of a local field

`Langlands.GroupScheme.IntegralModel.TorusModelCocharacterStatement` is a proposition; this
module states it and does not prove it.

For a nonarchimedean local field `F` with ring of integers `𝒪 = 𝒪[F]`, a group scheme `T` over
`Spec F` and an integral model `M : LocalFieldIntegralModel F T` (an affine, flat group scheme
`M.group` of finite type over `Spec 𝒪` with an isomorphism `M.genericIso` from its generic fibre
to `T`) such that `M.group` is a torus over `𝒪` in the sense of `RelativeTorus.IsTorus` (it
becomes a finite split torus on an étale cover of `Spec 𝒪`), the statement asserts: for every
cocharacter `μ : 𝔾_m → T` over `F` there is a cocharacter `χ : 𝔾_m → M.group` over `𝒪` with

`Dynamic.baseChangeCocharacter (Spec.algebraMap 𝒪 F) χ ≫ M.genericIso.hom = μ`,

that is, the base change of `χ` to `F`, followed by the generic identification, is `μ`. The left
side is the generic cocharacter `M.genericCocharacter χ` of the module
`Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic`, written out so that this module needs
only light imports.

## Mathematical content and provenance

This is a derived statement. A torus over the complete discrete valuation ring `𝒪` splits over
the ring of integers of a finite unramified extension of `F`; there, cocharacters of the split
torus over the integers and over the field coincide (both are `ℤ`-valued on the connected
spectra), and a cocharacter defined over `F` is invariant under the Galois group of the
extension, so its extension over the integers is Galois invariant and descends to `𝒪`. The
étale-local splitting of tori over a base and the descent of their homomorphisms are treated in
Conrad, *Reductive group schemes* (2014), Appendix B, "Groups of multiplicative type" (source
`conrad-2014-reductive-group-schemes`).

The statement is used for the torus `T*` of a model in good position of the connected
centralizer in Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009)
(source `waldspurger-2009-twisted-weighted-fl`), §4.4, pp. 146–147: a cocharacter of the split
centre `A_R` of a Levi subgroup containing `T*` factors through `T*` and is therefore defined over
`𝒪`, so that its centralizer in the integral model of the centralizer is an integral model of
the Levi subgroup `L_Q`, with integral points `K_η ∩ L_Q(F)`.
