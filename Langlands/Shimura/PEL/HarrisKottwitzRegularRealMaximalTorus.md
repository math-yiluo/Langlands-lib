# Real maximal tori of regular Harris similitudes

`RegularRealMaximalTorusStatement D C` asserts that the scheme centralizer of the real extension of a regular rational Harris similitude is represented by a maximal real torus. It also supplies a real point of that torus whose image, expressed in affine coordinates, is the diagonal extension of the original similitude.

The proof base changes the represented rational centralizer to \(\mathbb R\). The rational centralizer is a torus by `regularRationalCentralizerTorus`, so its base change is a torus. The real section lies in the centralizer since it commutes with itself. Every containing torus is commutative and contains that section, so its points on every test scheme centralize the section. The represented subgroup functors are therefore equal, and the inclusion is an isomorphism. Naturality of the affine point comparison identifies the scalar extension of the section with the diagonal real similitude.
