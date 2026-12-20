# Root-space identities from the classical trace calculation

`Langlands.Endoscopy.Tempered.MinimalKottwitzStatement` relates the two
root-space identities used in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D, Lemmas D.3.1–2 (pp. 185–188), to the explicit calculation in
D.5 (pp. 189–195). The last implication specializes to the numerical and
quadratic-form hypotheses suggested by choosing the transferred torus on
the endoscopic side to be the minimal Levi torus $T'$.

Work over a `PadicField` with a prime $p$, its topological data, an additive
character $\psi$ and a single self-dual Haar measure $\mu$. The spaces are
finite-dimensional with their module topologies. `MatrixTrace` associates a
pairing with its list of toral coefficients for a split symplectic or odd
special orthogonal Lie algebra, an even special orthogonal Lie algebra, or a
unitary Lie algebra over a quadratic field. Assume the lists $C,C_1,C_2$ for
$\beta,\beta_1,\beta_2$ satisfy `CartanLines.Endoscopic` and the diagonal of
$\beta'$ is the sum of the latter two diagonals under a continuous additive
isomorphism. These are conditions on forms and ranks.

Use `D : WeilData ψ β β'` with its common toral form, root decompositions,
rescalings and splitting comparisons. Assume the values $\epsilon_T$ and
$\epsilon_{T'}$ at $\psi$ are respectively the Tate product for $C$ and the
product for $C_1,C_2$, all evaluated with $\mu$. Also assume
$\Delta_s=\Delta_{\rm opp}$ as in the choice of splitting adapted to the
opposite orbit in D.5. Then

1. The Fourier transfer factor times $\Delta_w/\Delta_{\rm opp}$ with orbit
   pairing one is one.
2. `D.Kottwitz`, the conjunction of the two root-space identities, is
   equivalent to the single identity
   $\gamma(\psi\circ Q')=\epsilon_S/\epsilon_{T'}$.
3. In particular `D.Kottwitz` holds if $\epsilon_S=\epsilon_{T'}$ at $\psi$
   and `OppositeIsotropic D.Q'` holds. The latter means that the space of
   $Q'$ is linearly isomorphic to a direct sum of two finite-dimensional
   spaces on each of which $Q'$ vanishes.

This deduction assumes the synchronized data and splitting comparison. It
does not construct the transfer of maximal tori or compute $\epsilon_S$ for
an arbitrary torus.
