# Coherence of the projective holomorphic structure sheaf

`projectiveSpaceHolomorphicStructureCoherent` proves
`ProjectiveSpaceHolomorphicStructureCoherentStatement` in every dimension
`n : ℕ`. This is the complex projective space case of Proposition 1(a) in
n° 3 of Serre's *Géométrie algébrique et géométrie analytique*, printed
pp. 5–6. [Serre's paper](https://numdam.org/articles/10.5802/aif.59/)

The integral model is the Proj of the polynomial ring in `n + 1` variables
over `ULift ℤ`. Its standard affine charts give smoothness over
`Spec (ULift ℤ)` by `smoothOfRelativeDimension_projectiveSpaceToSpec`.
That spectrum is terminal among schemes. The proof transfers smoothness
along the resulting isomorphism to the chosen terminal scheme and then
uses stability under base change to `Spec ℂ`. This gives smoothness of the
structure morphism of `complexProjectiveSpace n complexBasePoint`.

The theorem `isCoherent_complexHolomorphicStructure_of_smooth` applies Oka's
theorem on the regular charts of this smooth complex scheme. It turns
local generators of stalk relations on affine complex space into generators
of section relations and transfers them along the chart isomorphisms.
The finite-type kernel criterion then gives coherence of the holomorphic
sheaf as a module over itself.
