# Smooth proper models with the full Harris torsion coefficient system

`CMHarrisCoefficientModel` pairs a smooth proper trait model of a level with an
inverse system of finite locally constant coefficient sheaves and a natural
identification with the original system on the generic fibre. Each stage is
annihilated by an integer outside the prime of the trait.

`cmHarrisCoefficientModel_of_componentModels` works at a place `v` of the
reflex field above a rational prime `p`, with a rational coefficient prime
`ℓ ≠ p`. Then every power of `ℓ` lies outside the prime of the trait at `v`, so
it is a unit on the trait. The theorem starts with smooth proper models over
the trait of the connected components of the level, carrying extensions of the
representative abelian schemes. On each component
and for each exponent, `exists_cmHarrisCoefficientTorsor_component_extension`
extends the corresponding finite étale coefficient torsor. The finite
coproduct of the component models is smooth and proper and is independent of
the exponent. The associated sheaves on this coproduct give the objectwise
extensions. The generic transition maps lift uniquely by
`finiteLocallyConstantDiagramExtension`, giving the required natural
identification.

The `ℓ`-power annihilators of the stages lie outside the prime of the trait
for the same reason.

`exists_cmHarrisCoefficientModel` holds at a fixed represented small CM level,
under the Harris coefficient-system hypotheses of the module, including the
existence and geometry of the dual schemes and rigidity at that level. It gives
a finite set `S₀` of rational places such that for every `p ∉ S₀`, every place
`v` of the reflex field above `p` and every rational prime `ℓ ≠ p`, one smooth
proper model over the trait at `v` carries the entire torsion diagram with its
natural generic comparison. The component models come from
`numberFieldAbelianModel`. The set `S₀` is independent of `ℓ` and of the
exponent, as the integral models of the components and their abelian schemes
are chosen before either.
