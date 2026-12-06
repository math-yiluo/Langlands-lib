# Diagonal fixed points of a field torus

The dual coordinates of a restriction of scalars of
\(\mathbb G_m\) along a finite field extension are indexed by
embeddings of the field into a splitting field. The scalar torus
maps to the constant coordinates by `fieldTorusDiagonal`.

The fixed-point calculation in Kottwitz (1992), §2, printed p. 658,
uses that the subfield of the division algebra is a field.
For a normal splitting field, Mathlib's normal lifting of
embeddings shows that any two coordinates are in the same Galois
orbit. `fieldTorus_eq_diagonal_of_fixed` concludes that a fixed tuple
is constant. `fieldTorus_eq_diagonal_of_frobenius_fixed` uses the
Library's Chebotarev prime realization to reach the same conclusion
from unramified Frobenius fixedness outside a finite set.
