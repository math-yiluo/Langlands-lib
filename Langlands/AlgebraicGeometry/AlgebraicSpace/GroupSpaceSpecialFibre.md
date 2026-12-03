# Scheme charts at points of the closed fibre over a Henselian DVR

`exists_scheme_chart_at_specialFibre_point` gives a point lift into an
open scheme chart for each closed-fibre point of an affine smooth atlas
of a separated group algebraic space over a Henselian discrete valuation
ring with algebraically closed residue field.

The group identity shows the closed fibre of the atlas is nonempty.
Choose a generic point of one of its components. Smoothness over the DVR
implies the atlas stalk there has Krull dimension at most one. The
schematic-neighbourhood theorem gives a scheme chart above an atlas open
containing the chosen generic point. This open meets the closed fibre
in a nonempty open and thus contains a rational point of that fibre.
Each closed point of the atlas fibre is also rational. Lift the two points
to integral sections through the smooth atlas, using Henselian lifting,
and translate the scheme chart by the quotient of their images in the group.

The pullbacks of the resulting open charts cover the closed points of the
atlas fibre. The fibre is Jacobson, so an open containing all of its closed
points contains every point. A point of a pulled-back open chart furnishes
the stated compatible lift.

The proof implements the schematic-locus and translation steps of
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.6, Corollary 3,
printed p. 164, PDF p. 171. The retained source is
`bosch-lutkebohmert-raynaud-1990-neron-models` with SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
