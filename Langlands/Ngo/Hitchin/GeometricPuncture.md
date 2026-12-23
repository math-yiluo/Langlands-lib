# Centralizer torsors on the punctures of a geometric curve

This gives the local vanishing used for the gluing construction of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §4.15, p. 84. It works with
the actual puncture objects of `FamilyDisc` and the pulled-back groups of
`DiscProduct.PunctureSections`.

`RegularTorusChart.isTorusAt` takes a field point in the chosen regular open.
Assume the toral map is surjective over that open and the outer cover is
surjective. Pull the outer cover back to the regular toral locus and pull
the resulting common cover back to the field point. The residue field of
any point of this last pullback gives a field extension with both lifts.
They form a `RegularTorusFrame`, so the chart for a finite free character
lattice identifies the pulled-back group with a split torus. Comparing
iterated and composite pullbacks gives the torus property at the original
field point. This step allows an arbitrary field.

Now take a smooth separated curve over an algebraically closed field $k$
and an algebraically closed test field $\Omega$ over $k$.
`DiscProduct.atPointEquiv` identifies the coefficient ring
$\kappa(x)\otimes_k\Omega$ at a closed point with $\Omega$. Indeed the
closed immersion of the residue point and local finite type of the curve
give a finite type field extension. It is therefore finite, and the ground
field is algebraically closed. The equivalence itself works for any test
field over $k$.

`DiscProduct.geometricPunctureSections` assumes the regular torus chart and
surjectivities above, disc coordinates at the finitely many closed marks,
and regularity of the parameter on their complement. Each puncture maps to
that complement by `punctureOpen`. Its centralizer is a torus by `isTorusAt`
and pullback comparison. Transport the algebraically closed field structure
to the coefficient ring and apply `punctureSection` over its Laurent field.
The resulting sections give precisely `PunctureSections`.
