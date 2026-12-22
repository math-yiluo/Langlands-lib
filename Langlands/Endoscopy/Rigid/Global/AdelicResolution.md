# Galois action on the adelic resolution

`Langlands.Endoscopy.Rigid.Global.AdelicResolution` constructs the discrete
Galois modules in the cochain complex of T. Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.5 pp. 39–40, after (3.17).

In the `Resolution` namespace, `AdelicT` and `AdelicU` are the
[split points](ResolutionPoints.md) with coefficients in the
[geometric adeles](AdelicBand.md). For a lattice $L$ with action $\rho$,
`Points.adelicAction` sends a point $p$ to
$$a\longmapsto\sigma\big(p(\rho(\sigma^{-1})a)\big).$$
On the right $\sigma$ acts through the first factor of
$\bar F\otimes_F\mathbb A_F$.

Assume $L$ finite free over $\mathbb Z$ and the action trivial on an open
subgroup. To prove `Points.continuous_adelicAction`, choose a finite basis.
For each basis vector take an open subgroup fixing its value under $p$.
Their intersection with the subgroup acting trivially on $L$ is open and
fixes the point on every basis vector. Equality on the whole lattice
follows by linearity after writing the unit group additively. Thus the
point stabilizer is open, giving continuity for the discrete topology.

The [actions on the two lattices](Resolution.md) satisfy these hypotheses.
Equivariance of the presentation, inclusion of the relations, and lattice
transitions yields `embed_smul`, `isogeny_smul`, `downT_smul`, and
`downU_smul`. In particular all maps in the finite level diagrams
respect the Galois actions used for the adelic cochains.
