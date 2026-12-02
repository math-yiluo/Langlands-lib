# Smooth integral models at finite concave depths

`UnramifiedConcaveModelExistenceStatement` states the model existence clause of
Kaletha–Prasad Theorem 8.5.2 over the integers of \(K=F^{\mathrm{ur}}\), where
\(F\) is a nonarchimedean local field. `BuildingData` supplies a connected
reductive group and its apartment for a maximal split torus \(S\). Its centralizer
is a torus, and the subgroup uses the minimal congruent filtration of this
torus as in §8.5.1 and Appendix B.10.8.

The function \(f\) is concave in the sense of Definition 7.3.1. The finiteness
condition tests the roots and zero. It permits ordinary and strict real depths
at those inputs, as in corrected §1.6. `depthMoyPrasad` uses the image of the
torus filtration at \(f(0)\) and all the root filtration subgroups. For a
multipliable root \(a\), the generators at \(a\) and \(2a\) give the block of
Definition 7.3.3.

The conclusion supplies an affine flat finite-type model of \(G\) with a generic
fibre identification, smooth over \(\mathcal O_K\). Under that identification
its integral points are \(G(K)_{x,f}\).

Sources are Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§8.5.1 and Theorem 8.5.2, printed pp. 310–311 (PDF pp. 341–342), and Definitions
7.3.1 and 7.3.3, printed pp. 246–247 (PDF pp. 277–278). The strict-depth
convention follows their *Corrections and additions* of 1 November 2024,
corrected §1.6 (PDF pp. 21–22).
