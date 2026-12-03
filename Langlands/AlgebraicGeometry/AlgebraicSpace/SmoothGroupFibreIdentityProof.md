# Constructing the open fibrewise identity subgroup

`smoothGroupFibreIdentity` chooses an affine étale chart through a
lift of the unit and an affine étale surjective base change over
which the chart has a unit section. Over that cover, it restricts
the chart to the open of fibre components through the section.
This open is smooth over the original base and remains étale as a
chart of the group presheaf.

The difference map from the square of this chart is representably
smooth. Its fppf sheafified image is a representable open subfunctor,
and the map from the chart square onto the image is geometrically
surjective. The square is quasi-compact, so one can restrict the
ambient étale atlas over this open to finitely many affine opens.
Their disjoint union gives the smooth affine atlas in the conclusion.

On a represented field restriction, the section-component chart
has image in the identity component and contains the unit. Its
difference image is the entire identity component. Pulling back
along the universal point of the represented restriction identifies
membership in the sheafified image with containment of the
scheme-point map in that component. On field sections these members
form a subgroup. Membership on an arbitrary test scheme is detected
by its residue-field tests, so there it is the intersection of the
preimages of those field subgroups.

## Mathematical origin

The construction proves the fibrewise identity-component assertion
used by Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §8.4
after Theorem 3 (printed p. 233, PDF p. 240). The pointed chart uses
the openness theorem for fibre components through a section. The
identification of the image over a field uses irreducibility of
the smooth field identity component via the field open-product
covering theorem.
