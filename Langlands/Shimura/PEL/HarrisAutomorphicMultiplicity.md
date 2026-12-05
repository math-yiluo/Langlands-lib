# Automorphic multiplicity for the Harris group

Let \(P\) be a `RealRepresentation` of \(GG(\mathbb R)\), and let \(U\) carry
a complex representation \(\pi\) of \(GG(\mathbb A_f)\). Write \(P_K\) for the
subspace of \(K_\infty\)-finite vectors.
`RealRepresentation.IsInfinitesimallyEquivalent` asks for a complex linear
isomorphism between the finite-vector spaces that intertwines \(K_\infty\)
and \(\mathfrak g_{\mathbb C}\). The finite-vector spaces carry the actions
used in relative Lie algebra cohomology.

`automorphicMultiplicitySpace D C P π` is the submodule of linear maps
\(P_K\otimes_{\mathbb C}U\to\mathcal A(GG)\) that intertwine \(K_\infty\),
\(\mathfrak g_{\mathbb C}\), and \(GG(\mathbb A_f)\).
The codomain is `D.automorphicForms C` with right translation and its
differentiated action. `automorphicMultiplicity` takes `Module.finrank` of
this submodule, with the convention that `finrank` is zero in infinite
dimension.

The construction expresses the multiplicity \(m(\pi_f\otimes\pi_\infty)\)
in the discrete automorphic decomposition using the finite vectors on the
real side and the smooth representation on the finite-adelic side. The
decomposition and its use in relative Lie algebra cohomology are in
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, second edition (2000), VII.5.1–5.2, pp. 147–148, and
Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), p. 655.
