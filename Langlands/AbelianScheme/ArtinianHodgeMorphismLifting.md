# Lifting abelian-scheme homomorphisms by Hodge preservation

`closedFormBasisOfFrame` builds the compatible closed-form data from a free
frame of the actual differential sheaf whose affine chart forms are closed.
The basis on each tuple intersection is the restriction of the same frame.
The two face restrictions of a vector on each overlap are equal, so the
form component of its Čech differential vanishes. The given closedness
condition supplies the exterior differential equation.

`exists_hom_lift_of_hodge_preservation` treats a homomorphism between the
actual reductions of two abelian schemes along `R → R ⧸ I` with `I² = 0`.
It uses finite affine covers compatible with the reduced map and a finite
basis of compatible closed forms on the target. The input condition says
that the corrected pullback sends the first Hodge step into the first Hodge
step. The actual reduced source is smooth, proper and geometrically
connected, so its global functions come from the base. The affine Čech
criterion then gives a scheme morphism lifting the reduced homomorphism.
Translation to the identity and pointed rigidity turn it into an abelian
scheme homomorphism with the same reduction.

`exists_hom_lift_of_hodge_preservation_local` supplies the closed-form
basis over a local rational base using the finite closed differential
frame of the target.

This is a fixed-cover form of the morphism criterion of Kai-Wen Lan,
*Arithmetic compactifications of PEL-type Shimura varieties*, revised 14
March 2021, Proposition 2.1.6.9, printed p. 136 (PDF p. 164), followed by
the normalization in Corollary 2.2.2.2, printed p. 144 (PDF p. 172).
The retained source is
`lan-2008-pel-thesis-revision-2021`, SHA-256
`a7a454f5d0735f4bf11f00a8afc14c361c5fc2cefd691d7466f7620ab4c3a079`.
