# The canonical derived-center embedding for endoscopy

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.2, uses the embedding of the center of the ambient group in the center of the endoscopic group to form the quotient by the derived center. `EndoscopicCenterStatement` asks for the restriction needed for this quotient, over the number field.

For an ordinary global datum and its realization, there is one closed central embedding of the kernel of the map from the derived group to the adjoint quotient into the realizing group. It must work simultaneously for every pair of chosen maximal tori with a geometric cocharacter identification matching their dual embeddings by conjugation in the ambient dual group. In the matrix realization the inclusion of the endoscopic dual group is literal. The cocharacter map goes from the endoscopic torus to the ambient torus, so pullback of complex characters goes in the reverse direction.

Compatibility means the pointwise equivalence in `EndoscopicCenter.agrees` for each geometric point of the finite subgroup and every evaluation at a root of unity. The quantifier on the embedding precedes the choices of tori and conjugator. No global vanishing condition on the connecting class is imposed.
