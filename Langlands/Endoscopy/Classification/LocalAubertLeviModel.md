# Rational Levi models and central translation

This internal result concerns the principal descent in the twisted GL step of AGIKMS, §5.4, Theorem 5.4.1. It relates a topological Levi model used for local descent to the rational Levi coordinates used for the geometric norm comparison.

## The topology on the Levi

`LeviModel.points` upgrades the given multiplicative equivalence on the Levi to a topological group isomorphism whenever the inverse of the ambient orbit model is continuous. The proof embeds the local Levi in the ambient group using the product chart at the identity of the unipotent radical. Composing the inverse Levi equivalence with this embedding gives the algebraic chart followed by the inverse ambient equivalence. This proves continuity. `LeviModel.reductive` uses the connected reductivity of a rational Levi to identify the actual local group with the rational points of a connected reductive group.

## Centers and translation

A central element in the local group commutes with every rational point under the Levi equivalence. The two multiplication morphisms therefore agree on a Zariski dense family of sections over the local field. `LeviModel.central` proves that they agree as morphisms and evaluates the equality on arbitrary test schemes. `LeviModel.geometric_central` uses the equivalence for points of a base change to deduce centrality over the algebraic closure.

`CentralRay.ofLeviModels` applies these results to the two central homomorphisms defining the translating step. Both Levi groups inherit second countability from their rational point realizations. The norm-line criterion uses the identity auxiliary projection, Galois stability, forward Levi matching, the implication between torus chambers, the matched central elements and the defining cocharacter. The geometric chambers and the comparison of transfer factors on these same chambers then give the central ray at the indicated power by `CentralRay.ofNormLine`.

The norm-line and measured-motion statements are parameters of this reduction. The measure normalizations, geometric data, central homomorphisms, torus conditions and factor comparison must be supplied on the chosen models.
