# Ordinary parameters in the closure used for completion

`Langlands.Ngo.OrdinaryCupStatement` relates the parameter of the ordinary comparison in `Langlands.Ngo.Ordinary` to the weights in `Langlands.Ngo.CompletedCosetMass`. It is an internal change of coordinates for the local comparison in Ngô, §§1.7, 1.11 and 8.2.

Fix a field isomorphism from the ambient orbit's separable closure to `SeparableClosure P.F` and a cohomology isomorphism carrying cocycles along it. `OrdinaryPair.InClosure` compares fixed dual points on the cocharacters of a finite Galois splitting field whose embeddings agree under that field isomorphism. The field and embeddings are existential. Every fixed point has such an image. `IsCompletedParameter` restricts to images whose source has the prescribed endoscopic coordinates in a lattice chart at a transferred cameral lift.

A character satisfies `HasCharacter` exactly when its values are given by the evaluation cup with one of these images after transport of cohomology. Each such image gives a character. This describes both directions of the correspondence without requiring a bijection between fixed points and characters. The statement does not produce a cameral lift or a lattice chart and does not assert the orbital integral identity.
