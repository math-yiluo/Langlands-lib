# Localization of the integrated characters of a positive expansion

In the passage to product characters in Arthur, *The Endoscopic
Classification of Representations*, §3.5, pp. 161–162, around
(3.5.9)–(3.5.11), a test has the unit outside a finite set of places.
`HeckeRamifiedStatement` gives a sufficient condition for the two
character identities `SpectralProducts` in `HeckeLocalization`. It
assumes `HeckeTensorStatement` and the trace basis and linearity laws
used there.

## The outside unit

For `M : D.ProductAt τ S`, `outsideUnits` consists of the points trivial
at $S$ and lying in $M.K_p$ at every finite place outside $S$. In the
localization application $S$ contains the infinite places. `CentralUnits`
requires $\chi$ to be trivial on the central subgroup elements with
trivial infinite component, trivial components at the finite places of
$S$, and components in $M.K_p$ elsewhere.

For any admissible central shift $z$ at $x$, the outside value is
$\chi(z)^{-1}$. Indeed, for another shift $y$ the ratio
$zy^{-1}=(xz^{-1})^{-1}(xy^{-1})$ satisfies the three conditions
in `CentralUnits`. Left translation of $x$ by an outside unit preserves
the set of admissible shifts as well as all components in $S$. Thus
every test represented by the product is left invariant under
`outsideUnits`, even where there are no shifts.

## The two kinds of inactive labels

For a localization $K$ of a positive expansion $E$, `TensorModel`
assumes `CompactCoordinates` for every datum in $K.U$ and `CentralUnits`
for the corresponding outside tests. Consider an assembled family $Y$.
If the datum of a label $\ell$ is outside $K.U$, its component of $Y$
vanishes by assembly. If its datum is in $K.U$ but $\ell$ is outside
`K.active`, `noFixed` requires that the representation have no nonzero
vector fixed by the outside units. The image of the integrated operator
lies in that fixed space by left invariance. The statement gives the
zero operator in both cases, hence zero trace.

## Active labels

For each active label, `activeDatum` is its datum in $K.U$. `productPoint`
evaluates the adele at each place, applies the group isomorphism for
that datum and uses `K.coordinate` to identify the resulting local
group with the group acting at `K.label`. `TensorModel` assumes
`ProductBasis` for these maps, the outside value and the specified
representations. Its normalization requires that the product of the
pullback scalars times the Haar scalar be one. Consequently, for a
local family $X$ assembling to $Y$, the character identity is

$$
 E.\mathrm{character}(\ell,Y)=
 \prod_{v\in S}(K.P_v).\mathrm{character}(K.\mathrm{label}(\ell)_v,X_v).
$$

This reduction leaves the representation and measure realizations as
inputs. It requires no linear independence of characters or restrictions
on repetitions among the global labels.
