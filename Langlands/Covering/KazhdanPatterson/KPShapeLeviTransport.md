# Transport between root-subset and block-shape covered Levis

For a central cover `σ` of `GL_r(F)` by `μ_n(F)` with an open local splitting,
`kpShapeLeviEquiv σ D I hB` identifies the covered standard Levi
`kpStandardLevi σ I` of a root subset `I` with the block-shape covered Levi
`leviPreimage B σ`, given `hB : kpRootShape r I = B`. It does not move
elements of the cover (`kpShapeLeviEquiv_coe`, `kpShapeLeviEquiv_symm_coe`). For
an element `g` normalizing both descriptions,
`conjugation_pullback_kpShapeLeviEquiv_apply` states that conjugating the
pullback of a representation by `g` agrees with pulling back its conjugate.

Two facts about pullback along an isomorphism of groups `e : H ≃* G` are
included. `IsIrreducibleSocle.comp_groupMulEquiv` transports a strong socle:
irreducibility is preserved, and every irreducible embedding of the pullback
is the pullback of an irreducible embedding. `equivOfCompMulEquiv` turns an
equivalence of pullbacks into an equivalence of the original representations,
with the same linear map.
