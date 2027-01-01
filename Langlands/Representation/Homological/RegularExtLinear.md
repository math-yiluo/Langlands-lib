# Linear pullback on regular Ext

For any degree $n$ and smooth complex representations $X,Y$ of a locally
compact Hausdorff totally disconnected group $G$, `regularExtPullback` is
the complex linear map

$$
  \operatorname{Hom}_G(X,Y) \longrightarrow
  \operatorname{Hom}_G(E^n(Y), E^n(X)),\qquad
  f \longmapsto E^n(f^{\mathrm{op}})
$$

where $E^n$ denotes [regular Ext](RegularExt.md). The instances
`regularExt_additive` and `regularExt_linear` also expose these properties
on the functor itself.

## Specialization of the right derived functor results

Take the opposite smooth category as source and smooth regular Hom as
the additive complex linear functor. The projective presentations of
[RegularExt](RegularExt.md) give injective resolutions in this source.
The general instances `rightDerived_additive` from
[RightDerivedAdditive](../../Cohomology/RightDerivedAdditive.md) and
`rightDerived_linear` from
[RightDerivedLinear](../../Cohomology/RightDerivedLinear.md) therefore
apply to every degree of regular Ext. They rely on computing induced
maps using sums and scalar multiples of lifts to resolutions.

The pullback precomposes `Functor.mapLinearMap` for regular Ext with
passage to the opposite morphism. This preserves the complex scalar
and reverses the direction, as in the dual resolution of Bernstein,
*Representations of p-adic Groups*, notes by Rumelhart, IV §5.1,
Definition 32 and the display defining $E^i$, pp. 99–100.
