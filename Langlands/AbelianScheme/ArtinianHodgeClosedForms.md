# Closed relative one-forms in the degree-one Hodge sequence

A finite frame of the relative differential sheaf over the local base identifies compatible Čech one-forms with tuples of compatible functions. Those function cochains come from unique scalars on the base. The module of compatible one-forms is thus the finite free module of scalar tuples indexed by the frame.

To check closedness on the supplied cover, the proof extends a scalar tuple to the doubled cover consisting of the given charts and their images under inversion. This one-form is odd because its coordinates are constant and inversion negates the frame. Its exterior derivative is Čech compatible and therefore even. Naturality also makes the derivative odd. It vanishes since the base is a rational algebra, and restricting the cochain to the original charts proves closedness there. This proves the finite free left term used in the degree-one sequence of Lan's revised thesis (14 March 2021), §2.1.6, p. 135, equations (2.1.6.5) and (2.1.6.6).

For a tuple with a single coordinate equal to one, the resulting
one-form on each chart is the corresponding affine frame vector.
`hodgeOneBasis_dOne` records its closedness, and
`exists_hodgeFrame_closed` supplies such a finite frame on an abelian
scheme over a local rational base.

For a refinement, restriction carries each global frame vector to
the corresponding vector and fixes its scalar coefficient. The
coordinate identifications on the two covers therefore show that
`closedFormsPullback_refinement_bijective` is a bijection.

The same frame identifies the rank of the compatible closed one-forms with
the rank of the global sections of the cotangent module at the identity
in `finrank_closedForms_eq_cotangent`. Both modules have a basis indexed by
the finite frame of the identity cotangent module. The ranks are taken over
the base ring and the ring of global functions of its spectrum, respectively.
