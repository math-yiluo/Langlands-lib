# Left exactness of primitive covector pullback

For an affine fppf short exact sequence \(G \to H \to J\) of commutative
group schemes over a perfect field of characteristic \(p\),
`DieudonneCovectors.fppfKernelEquiv` identifies the primitive covectors
of \(J\) with the kernel of restriction from \(H\) to \(G\). The forward
map is pullback along \(H\to J\).

The universal point of \(J\) lifts along \(H\to J\) after a faithfully
flat extension of its coordinate algebra. In particular the Hopf
pullback of \(H\to J\) is injective. For a primitive covector of \(H\)
that restricts to zero on \(G\), any two lifts of a quotient point give
the same evaluation. Their difference lies in \(G\), and evaluation of
a primitive covector is a homomorphism.

The two evaluations on the overlap of the extension agree, so the full
covector descends. Pulling back to the common extension of the two
coordinate algebras shows that the descended covector recovers the
original covector on \(H\). Injectivity of the induced tensor map
reflects the primitive coproduct identity.

This is the left exactness argument for the covector construction of
Jean-Marc Fontaine, *Groupes p-divisibles sur les corps locaux*,
Astérisque 47–48 (1977), Chapter III, §§1.2–1.5, pp. 125–129. The proof
uses the local lifts of affine fppf short exactness and coefficientwise
faithfully flat descent.
