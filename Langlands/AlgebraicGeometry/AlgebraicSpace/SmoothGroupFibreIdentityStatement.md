# An open fibrewise identity subgroup over a noetherian local spectrum

`SmoothGroupFibreIdentityStatement` takes a group presheaf on schemes
over a noetherian local spectrum. It assumes an étale surjective scheme
atlas smooth over the base, and a smooth scheme representing the
restriction of the presheaf along each field-valued base point.

The proposition gives a representable open subfunctor whose values are
subgroups on all test schemes. It has an étale surjective atlas from
an affine scheme smooth over the base. On any test over a field-valued
base point, a section belongs to the subgroup exactly when its
corresponding scheme map has image in the connected component through
the rational unit of the field group.

## Mathematical origin

The fibrewise identity component and its openness are described in
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §8.4 after
Theorem 3 (printed p. 233, PDF p. 240), referring to EGA IV, 15.6.5.
The formulation uses a scheme atlas smooth over the base. Restrict
an affine chart near a lift of the unit over the closed point to
the fibre components through a section after an étale surjection.
The fppf image of the difference of two chart points is open and
selects the field identity components. Its source is quasi-compact
by noetherianity. Finitely many affine opens of an étale atlas of
the image therefore suffice, and their finite disjoint union gives
the affine scheme atlas.
