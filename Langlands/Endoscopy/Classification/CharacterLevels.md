# Finite character tables for the determinant tests

For a parameter $x$, let $J$ be the occurrences of the proposed packet and $S$ the set of distinct labels. The linear map `characterValues` sends a test to the vector of ordinary distribution characters indexed by $S$. By contrast, the linear form `weightRow` associated to a representative $s$ is
\[
  v\longmapsto\sum_{j\in J}\langle s,j\rangle v_{\pi_j}.
\]
The distinction retains every multiplicity. This is an internal criterion for the determinant convention and operator comparisons of [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Remark 1.6.2 on pp. 22–23 and §1.10 on pp. 29–31.

`CharacterLevel` chooses a single compact open subgroup and, for each side $d$, a [coset basis](ComponentCosets.md) for the vector of character values there. `exists_inside` gives such a level inside any open subgroup. By `bound` at most $|S|$ cosets are needed per side. The columns are the evaluations at the corresponding indicators. These bases depend only on the list of character distributions and the two sides. Their construction is existential.

`Orthogonal` requires the row at zero and each row at a block generator to annihilate the columns on side $\det(s)+1$. This is the ordinary bilinear evaluation, with no complex conjugation. `orthogonal_iff` identifies these finite equations with `GeneratorVanish`. In the distribution at $s+s_\psi$ the two Arthur shifts cancel. The remaining normalization is a nonzero inverse index. Vanishing of the linear form on the columns is equivalent to vanishing for all tests on the prescribed side.

At positive degree with constant pairing on fibers, regular Haar measure in the even orthogonal case and invariance of dimensions under conjugate duality, `evenAction_iff` applies the [criterion for repeated labels](FiberGenerators.md). In the full even orthogonal case the finite equations are thus necessary and sufficient for the determinant action.

For the whole presentation, `WholeModel.generatorTests_iff_orthogonal` uses the identity parabolic model alone. Every Weyl element there is the identity. A word with shifted component $s+s_\psi$ is the residual letter at $s$, and the whole model gives the packet distribution. This allows the finite tests before proving the target intertwining relation. Once that relation is given, `generatorTests_iff_of_alir` works for any presentation. Neither criterion establishes the numerical equations on its own.
