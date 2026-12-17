# Connectedness of the cameral curve and its pullback

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.6.1,
pp. 63–64, asserts connectedness of both geometric curves for every
parameter in $\mathcal A^\heartsuit$ when $\deg D>2g$. Here the ground
field is already algebraically closed. The curve is smooth of dimension
one, proper and geometrically connected. `Curve.degree` uses the difference
of Euler characteristics and `Curve.genus` the arithmetic genus.

`CameralConnectedStatement` uses a reduced root datum on finite free
lattices, a base in the range `GoodCharacteristic`, a finite group of
outer symmetries acting through root datum automorphisms, its étale torsor,
and a toral twist with dilation. The map of interest is `E.twistedCover D`.
A rational parameter `a` is a family over the identity of the field spectrum.
Membership of the unique base point in `genericallyRegular` means that the
inverse image of `E.twistedRegular D` on the curve is nonempty.

The splitting scheme `R` is finite étale and connected over the curve,
with a section of the outer torsor on `R`. The assertion concerns the
underlying topological spaces of the pullback by `a` and of its further
base change to the splitting cover. No smoothness of either cameral curve
is required. The source chooses a Galois splitting cover. The statement
allows any connected finite étale splitting cover, since a connected Galois
cover dominating it still trivializes the torsor and connectedness descends
along the resulting surjection. This module states the result.
