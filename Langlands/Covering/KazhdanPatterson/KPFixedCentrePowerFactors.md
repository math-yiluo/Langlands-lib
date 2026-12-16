# Matching factors at one finite place

`KPTraceCoverData.HasPowerFactors` describes the local factors of a tensor test at a finite place. Start with a Schwartz–Bruhat function on the twisted extension supported above regular powers. Take its star pullback on the linear group and its projection to the prescribed genuine character on the covering group, transporting the latter to the adelic local model. Multiply these two functions by the respective positive scales. They are locally constant and satisfy `LocalTest`. After averaging against the restricted central characters, they satisfy `IsKPPowerMatch`. If the original test lies over regular elliptic powers, both averages have regular elliptic support under projection.

`exists_powerFactors` gives such scales for the specified Borel Haar measures on the two centres and a local splitting datum inducing the given topology. The scales work simultaneously for all the tests and for every compatible pair of central characters whose ordinary character is trivial on the positive real ideles.

## Derivation

Use Haar measure on the local field units and the measure on the full twisted centre supplied by `exists_kpPowerMatch`. The torus identity follows from the finite-place cocycle formula. Haar rescaling on the scalar centre and rescaling after genuine projection give the two constants before any characters are chosen. The scalar restriction of the ordinary character has open kernel by continuity and van Dantzig's theorem. `linearRestriction_scalar` and `coverRestriction_local` identify the restrictions with the characters in the coefficient and scalar power identities. Rewriting both averages with the rescaling identities gives the desired matching.

A nonzero summand in the star pullback lies over the power of its argument. Regular ellipticity of that power implies regular ellipticity of the argument. Genuine projection also preserves the elliptic support condition. For either group a central translate projects to a scalar translate, so averaging preserves this condition as well.
