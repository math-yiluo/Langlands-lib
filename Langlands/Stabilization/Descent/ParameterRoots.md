# The neutral Weyl group at an arbitrary torus parameter

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2 (2016), VII.1.1, p. 749, describe the roots of the connected
centralizer and its Weyl group before imposing the cocycle conditions (1)
and (2). `ParameterRootsStatement` formulates the Weyl group comparison
in the point coordinates of `TwistedElliptic.MW.Frame` over a number field.

An index `a : A.T.OrbitRoot` is an absolute root with a lift of its coroot
and the two descended orbit sums. These indices retain repetitions of a
restricted root. The finiteness assertion uses this indexing convention.
Its mathematical origin is the finite absolute root system and uniqueness
of the lifts and sums in `EndoscopicTorus.OrbitProperties`. The character
`a.normRoot` pulls back along `conorm` to the product of the distinct
characters in the orbit under the pinned twist. In particular this product
is trivial on the centre, as asserted in the third clause. This permits a
change of the central representative of the twisted origin in the root test.

For each index the second clause supplies a reflection in `A.T.weyl`.
`Reflects a.endoPair` specifies the operator on the coinvariant torus.
The character in `endoPair` is doubled when twice the restriction is a
root, as in the folded reflection formula. The **test** always uses the
unscaled norm. In `OrbitRoot.active` its required value is −1 when the
restriction is twice another restricted root (`Long`, type 3), and 1
otherwise (types 1 and 2).

For `A.T.Represents q m`, the point `q` comes from a torus element with
coinvariant class `m`. The last clause identifies two subgroups of the
automorphisms of the coinvariant torus. On the left `A.localWeyl q` uses
normalizer lifts in `L.connectedPoints q`. On the right `Subgroup.closure`
is algebraic generation by precisely the reflections of active indices.
Repetitions do not change this subgroup. This is the description of
W(μ) on p. 749 in the chart with a fixed twisted origin. It concerns every
such `q` and `m`, with no rationality, ellipticity or special prenorm
hypothesis. The sign convention and reflection operators are those of
`TwistedElliptic.CentralWeylReduction`. The comparison here requires no
mark or endoscopic alignment.
