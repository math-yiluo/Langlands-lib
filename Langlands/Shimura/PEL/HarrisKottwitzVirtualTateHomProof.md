# Tate comparison for two virtual twists

`virtualTwistTateHom` proves `VirtualTwistTateHomStatement` for two virtual twists of equal period over the geometric residue field and any prime $\ell\ne p$.

For one twist, `virtualTwistTate` realizes every operator commuting with virtual Frobenius by an element of the extended rational endomorphism algebra. The linear equivalence from endomorphisms to self-morphisms identifies its action with the extended rational Tate Hom map, as checked on pure tensors. The identity `VirtualTwist.rational_frobeniusP` expresses the rational Frobenius in terms of the prime-local twist.

The two arithmetic pullbacks agree because each is the same iterate of Frobenius. Apply `virtualFrobenius_intertwiners_le_range_of_centralizers` from `Langlands.AbelianScheme.VirtualTateProduct`. Each product twist needed there has the given positive period, so the preceding centralizer comparison applies. This gives the full range assertion for morphisms between the original twists.

## Rational isomorphisms with algebra action

`VirtualDatum.exists_intertwiner_of_tate` applies the comparison to virtual data $X,Y$. Assume an isomorphism of their rational Tate spaces at one prime $\ell\ne p$ intertwines virtual Frobenius and the actions of every element of the PEL algebra. Frobenius compatibility puts this isomorphism in the extended Hom image. The geometric residue field is algebraically closed of characteristic $p$, so the extended Tate Hom map is injective and the prescribed dimension gives finite Tate rank.

`RationalTateIsomorphism.exists_simultaneous_intertwiner` supplies a rational morphism inducing a Tate isomorphism and satisfying both sets of equations. Over the geometric residue field `RationalTateIsomorphism.toIso` makes that morphism an isomorphism in the rationalized category. Its two families of equations give `X.Intertwines Y` on the forward map. The conclusion concerns the underlying rational objects with action and leaves comparison of polarizations separate.
