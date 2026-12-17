# Cameral presentations at all geometric points

In the localization of the cameral defect in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Corollary 4.9.4 and Proposition 4.9.5, p. 70,
the local dimensions must be defined even at points where they vanish.
The following existence results supply the disc presentations used in
that comparison. They use the good characteristic hypothesis for the
root datum and the specified compatibility of the Weyl action and frames.

`existsCameralDisc` starts with a formal disc over an algebraically
closed field $K$, an extension to an algebraically closed field $\Omega$
and a section whose restricted regular semisimple locus is nonempty.
Choose invariant generators over $K$ by `toralPolynomiality` and trivialize
the line bundle and outer torsor on the original disc. The coordinate
identity in `toralDisc` expresses the extended section by a toral arc
over $\Omega$. Its discriminant is nonzero by
`DiscCover.discriminant_ne_zero`. Good characteristic passes to both
fields since they have the characteristic of the base. The
`Local.lieDefectIndex` theorem gives finiteness of the cameral algebra
over $\Omega[[t]]$. Representability of the torsor realizes the
restricted frame by a map to the chosen cover. `DiscCover.framed_square`
then supplies the equivariant pullback square in `IsCameralDisc`.

`existsCameralDisc_at` specializes this to a generically regular family
on a smooth geometrically connected curve. At any geometric parameter
and any point of its curve, `smoothCurveFormalDisc` gives a formal disc
with that centre. Compatibility of the generically regular locus with
pullback implies that the regular open in the fibre contains a point.
By `FormalDisc.extend_preimage_ne_bot` its inverse image on the disc
is nonempty. The first theorem applies with the identity field map.
