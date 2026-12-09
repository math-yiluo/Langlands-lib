# Eventual positive-degree vanishing on complex projective space

`ProjectiveSpaceAnalyticHigherVanishingStatement` says that for each coherent holomorphic module and each positive cohomology degree, its cohomology in that degree vanishes after every sufficiently large nonnegative twist. It assumes finite-dimensionality of analytic cohomology, coherence of the projective scalar units, and the closed-immersion vanishing-germ comparison.

The proof is by induction on projective dimension, starting with the cohomology of a point. In positive dimension it uses the two coordinate sections of the degree-one twisting line with indices \(0\) and \(1\). Each nonzero section among the first coordinate and the differences of the second coordinate with a complex multiple of the first gives an eventually surjective transition on cohomology. Indeed, the induction hypothesis applies to the kernel and cokernel supported on the corresponding hyperplane, and the long exact sequences give the surjectivity.

The two coordinate transitions commute in consecutive degrees, and the map for a difference of sections is the same scalar difference of the maps. The finite-dimensional pencil argument gives eventual vanishing for the iterated twists. The iteration isomorphism transfers this result to the integer twisting lines.

The vanishing assertion is the one in Serre's Lemma 7. The proof uses the hyperplane kernel and cokernel construction from Lemma 8 and applies it to a pencil. [Serre, *Géométrie algébrique et géométrie analytique*, no. 16, Lemmas 7 and 8](https://www.numdam.org/item/AIF_1956__6__1_0/).
