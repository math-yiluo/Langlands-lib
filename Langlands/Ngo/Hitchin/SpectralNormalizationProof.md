# Universal normalization and the defect strata of spectral curves

`Langlands.Ngo.Hitchin.spectralNormalization` proves
[`SpectralNormalizationStatement`](SpectralNormalization.md), which
formalizes the spectral family argument in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §5.1, pp. 90–91.
It applies `spectralNormalization_of_serreDeltaSpecialization` to
[`Langlands.AlgebraicGeometry.serreDeltaSpecialization`](../../AlgebraicGeometry/SerreDeltaSpecializationProof.md).
The base \(A\) is Noetherian because it is of finite type over a field.

The [reduction](SpectralNormalizationReduction.md) shows that the
geometric fibres are reduced projective curves of pure dimension one.
It identifies their normalization families with ordinary normalizations
and constructs the universal family over a separated finite type map
\(p:B\to A\) bijective on geometric points. On \(B\) the component
count is the rank of a finite étale scheme. The defect \(\delta(a)\)
can be computed on any geometric lift of \(a\) with any normalization.
Over the local scheme at \(c\in B\), the additive normalization quotient
gives a finite free module whose rank computes \(\delta\circ p\) at
\(c\) and all its generalizations. Thus both functions on \(B\) are
locally constant. Quasi-compactness of \(B\) and surjectivity of \(p\)
give finite range for \(\delta\) on \(A\).

Specialization enters in proving that each upper level
\(S_d=\{a\in A\mid d\leq\delta(a)\}\) is closed. The specialization
theorem compares the defects of two geometric fibres using a common
discriminant bound for their normalizations. The defect never decreases
under specialization, so \(S_d\) is stable under specialization.
Each point of \(S_d\) lifts to \(p^{-1}(S_d)\), which is stable under generalization
by local constancy. Hence a generic point of any irreducible component
of \(B\) containing that lift still lies in \(p^{-1}(S_d)\).
It follows that \(S_d\) is the union of the closures of the images
of all such generic points. There are finitely many because \(B\) is
Noetherian. This proves closedness directly, and
\(S_d\setminus S_{d+1}\) is the locally closed stratum of defect \(d\).
