# Proof of the twisted height comparison

`twistedNormalization` proves
[`TwistedNormalizationStatement`](TwistedNormalization.md).

For a common regular point, `LeviCoordinates.fixed_le_levi` places the
full centralizer functor in the embedded Levi. Factoring its representing
map and restricting to the identity component proves equisingularity.

Each logarithmic chart has the same origin, as one sees by evaluating
the common twisted embedding at the identity. Its Levi and radical are
preserved by the twist at that origin. Applying `mapsRange` to the twist
and its inverse proves equality of the parabolic images. The rational
enumeration therefore places each chart in a fixed chamber, in particular
the base chart. Conversely, `Aligned.complete` supplies a logarithmic chart for each
fixed chamber. Equality of the two ranges allows the logarithmic
charts to repeat a parabolic.

For a matched pair of charts, write $g=mnk$ in Iwasawa coordinates.
Factor the inclusion of the first parabolic through the second and
apply the latter's Levi retraction. Each rational character pulled back
to the first radical is trivial by unipotence. Thus the valuation height
of $nk$ vanishes, and the height of $g$ is the valuation height of $m$.
The logarithmic height of $m$ is $\log q$ times this vector by
[`localHeightWeight`](../../Endoscopy/Weighted/LocalHeightWeightProof.md).
With the negative sign used for both vertices, compatibility of the
projections gives

$$
 -H.D.\mathrm{height}_i(g)=(\log q)\, e(D.\mathrm{vertex}(g,a)).
$$

Applying this identity in both directions of the chamber comparison
gives equality of vertex sets.

The two inclusions of parabolic images and the equality of vertex
sets supply the `HeightMatch` needed by
[`twistedArthur`](TwistedArthurProof.md). Its comparison with the
equisingular integral gives the factor $c(\log q)^r$. Here
$r=\dim_{\mathbb R}D.V$ is the dimension in which hull volume is
measured, and $c$ comes from the assumed equality of Haar measures
$dV_H=c\,e_*dV_D$. At factor one,
substitution in the two regular-row conditions proves their equivalence.
