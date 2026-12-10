# Cohomological induction on compact boxes

Cartan proves finite generation and acyclicity simultaneously on compact
boxes in Exposé 19, §2 (`cartan-1951-52-seminaire-expose-19-stein-proof`).
Here the neighborhood property is a parameter, and the theorem assumes
the gluing and degree-zero splitting needed in that induction.

The family of sheaves may have different base spaces embedded in the
same real coordinate space. The statement covers each coordinate box
contained in the image of the relevant embedding. Its hypotheses on a
face give degree-one vanishing for the whole family wherever that face
is contained in the image. In the analytic argument this allows the
degree-one hypothesis to be used for a relation sheaf defined on a
neighborhood of the face.

The proof inducts on the finite set of coordinates allowed to vary.
With no varying coordinates, the box is a singleton. Otherwise, each
level of a selected coordinate fixes that coordinate. The induction
hypothesis therefore applies to every such level. The neighborhood
property extends from a level to a small interval around it by compactness
and then to the full interval by adjacent gluing. The positive-degree
vanishing follows from the cohomology interval criteria. Degree one
uses the stipulated splitting of degree-zero overlap classes, and higher
degrees use vanishing near the level in the preceding positive degree.
