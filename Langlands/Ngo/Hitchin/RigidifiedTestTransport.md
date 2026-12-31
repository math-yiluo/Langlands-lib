# Multiplication in a comparison of framed torsors

For the change of curve in `rigidifiedCurveChange`, one must transport
the classifying map while preserving multiplication on a specified group.
An equivalence of the groupoids on each test alone does not give this
compatibility.

`MarkedTests.GroupModel` expresses classification by points of a fixed commutative group scheme. It retains thinness, naturality and compatibility with contracted products. For the tests of a marked parameter, `ofRepresentation` takes these data from a rigidified representation. Conversely `representation` uses the classifying function on the quotient by isomorphisms. Surjectivity and the criterion for equality of points give a bijection, and naturality gives the presheaf isomorphism. Smoothness of the group is supplied separately.

`GroupModel.transfer` takes a comparison of marked tests with fibre equivalences that respect contracted products. The source groups on the test curves must be commutative. On the target the product law is required whenever the corresponding group is commutative. It sends an object in the target fibre to the classifying point of a preimage. Full faithfulness gives independence of the preimage and the criterion for equality. It also transports thinness. The restriction comparison gives naturality. Given two target objects, compare the image of a product of preimages with a contraction of the objects using the chosen isomorphisms. Affineness of the target fibre groups supplies this contraction.

`factor_multiplicative` checks the product condition for `MarkedTests.factorComparison`. Changing the action via a group isomorphism retains the underlying product map and its frame. Restriction to an isomorphic test curve then respects both by `FramedTorsor.restrict_product`.
