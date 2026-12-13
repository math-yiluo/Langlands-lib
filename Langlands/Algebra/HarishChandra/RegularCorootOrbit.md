# Weyl orbits at real coroot-regular parameters

For the comparison of regular exponents in Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–436 and 462, it is useful to index the distinct terms by the complex Weyl group. This module derives the requisite injectivity criterion for the Library's `rootReflectionGroup`.

`IsNormalizedCoroot α h` requires a pair of opposite root vectors with bracket $h$ and $\alpha(h)=2$. These are exactly the data used to define the generating reflections. `IsRealCorootRegular` requires real nonzero parameter values on every such $h$.

Lie algebra equivalences carrying one Cartan to another transport these brackets and their weight equations. Thus the parameter condition pulls back along such equivalences. The lift of each Weyl element to a Lie algebra automorphism provided by `RootReflectionGroupFiniteProof` shows that the condition holds throughout the orbit. The same lift for a generator shows that conjugation by it takes generators to generators.

For a reflection associated to $(\alpha,h)$, the displacement of $\nu$ is $-\nu(h)\alpha$. Under the parameter condition this is nonzero, spans the displacement line, and the corresponding displacement of every orbit point is a real multiple of it. Finiteness for split Cartans and `RegularReflectionOrbit.injective` give `IsRealCorootRegular.injective`.
