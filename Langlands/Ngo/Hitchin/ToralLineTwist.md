# The twisted toral cover and the regular semisimple open

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §§4.2.3 and
4.5, uses the morphism $\pi\colon\mathfrak t_D\to\mathfrak c_D$ and the
open in $\mathfrak c_D$ where the discriminant is invertible. Pulling back
$\pi$ by a parameter gives the cameral cover.

Let $S$ be a scheme over a ring $R$. Let `A` be the `ToralTwist` of the
split root datum construction by an étale right torsor on $S$ acting via
root datum automorphisms. Let `E` be its compatible dilation, and $D$ a line
bundle on $S$. In `Langlands.Ngo.ToralTwist.Dilation`, `E.twistedSpace D`
and `E.twistedBase D` are the associated schemes for the two scalar actions.
Equivariance of the toral map induces `E.twistedCover D`. The discriminant
changes by a power of the unit that changes the frame. Its nonvanishing
open is therefore stable, giving `E.twistedRegular D` by `LineTwist.twistOpen`.

`chartIso_twistedRegular` and `chartIso_twistedCover` identify the open
and map in a frame of $D$ with those of `A`. In addition, given a section
of the outer torsor on the test, `baseCoords` and `spaceCoords` give
coordinates in the split schemes. `preimage_twistedRegular_coords` computes
the open using `toralRegular`, and `baseCoords_cover` identifies the map
on points with the split `toralCover`. `baseIso_cover` gives the commutative
square of schemes after base change, by composing the two chart squares and
using naturality of the comparison between successive pullbacks and their
composite. The construction assumes the toral twist and dilation data.
