# Framed representatives at points of a Harris level

`cmHarrisPointComponentMap` factors a geometric point through the open connected component that contains it. The source of the point is the spectrum of an algebraically closed field, so its sole component inclusion is an isomorphism. The component restriction formula gives the projection identity. Since the component inclusion is a monomorphism, any precomposition that fixes the original point fixes the component map too.

`cmHarrisComponentInclusion` regards the component inclusion as a morphism between componentwise admissible bases. Applying `cmHarrisFramedRepresentative` to this morphism and the factored geometric point gives a representative of the corresponding pointed class. The pointed representing equivalence and surjectivity of `classOf` give the polarized level data and its determinant and numerical conditions. A representative of the invariant orbit supplies the actual adelic frame.
