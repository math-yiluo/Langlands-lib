# The ambient character of a dual cycle

For the abelianization used in the character comparison of Waldspurger IV §5.4, `TorusAbelianization.character` constructs a homomorphism on the rational points of the ambient group. The input is a dual cycle and a pairing of its complex with the geometric complex of `AmbientTorusComplex`. The geometric field is an algebraically closed Galois extension. Identifying a specific dual cycle and pairing for a given character remains a separate step.

## Multiplication and independence

`rep_mul` proves that two representatives multiply componentwise if the torus term and all the values of the covering cochain in the first representative are central in their respective groups, and the product cochain is regular. The first centrality condition moves the torus term past the second lift. The second puts the product of the two Galois defects in the order required for the defect of the product lift. `pair_eq` gives independence of representatives by the boundary calculation `TorusAbelianization.change` and invariance of the pairing.

In the geometric complex the first centrality condition can be achieved by `exists_rep`. It implies the second. Indeed, the projection of a cochain value is the ratio of a Galois translate of the central point and that point. `central_of_projection` shows that a lift of a scheme-central point is itself central. Its commutators map to the identity, so they lie in the central kernel. Triviality of the second centre modulo the centre for a connected reductive group finishes the argument.

`ambient_rep_mul` applies these observations, using closure of locally constant cochains under multiplication. `exists_character` chooses representatives with central torus term and uses multiplicativity of the pairing and independence to obtain a homomorphism. `hasParameter_iff` identifies the characters having the indicated parameter with this single homomorphism.
