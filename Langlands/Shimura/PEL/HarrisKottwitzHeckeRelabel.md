# Changing representatives in a tame Hecke correspondence

Let $U$ be compact open. If $x$ and $g^{-1}xg'$ belong to $U$,
right translation by $x$ gives `heckeRelabelIso` from the Hecke source
$U\cap gUg^{-1}$ to $U\cap g'Ug'^{-1}$. Indeed, the two membership
conditions in `LevelHecke.mem_heckeLevel` transform by conjugation by
$x$ and $g^{-1}xg'$ respectively. Translation by $x^{-1}$ is inverse.

`HeckeRelabel.homEquiv` applies more generally to an isomorphism of tame
levels for which the two composites with the new legs agree with the old
legs modulo right multiplication by the target level. Representability
turns these coset equalities into equalities of maps of integral schemes.
Postcomposition thus identifies the morphisms satisfying the fixed-point
equation for any endomorphism of the test scheme.

`HeckeRelabel.tuple` translates a `FixedTuple` witnessing the original
equation. The representative has the required class on each connected
component by `class_comp_levelMap` and `componentClasses_translate`.
The equality of the translated orbits on each leg allows the virtual
prime-to-$p$ isomorphism to be used unchanged. These are consequences of
the class tower and orbit definitions in `HarrisKottwitzPrimeToLevel`
and the represented-point identities in `HarrisKottwitzIntegralNormalAction`.
