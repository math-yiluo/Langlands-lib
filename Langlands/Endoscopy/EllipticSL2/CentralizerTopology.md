# Topology on the elliptic centralizers

Work in `Langlands.Endoscopy.EllipticSL2`. For a proper normed field $F$
and a nonsquare $d\in F$, the norm-one torus $T$ of $F(\sqrt d)$ is a
compact Hausdorff topological group for `torusTopology`, the topology
induced by the [matrix embedding](Matrix.md). This instance is local.
For $z=a+b\sqrt d\in T$ with $b\ne0$, $u\in F^\times$ and either
[representative](Orbital.md) $\delta_i$, the map
$$
 T\longrightarrow C_{\mathrm{SL}_2(F)}(\delta_i),\qquad
 w\longmapsto \mathrm{orbitRep}(w,u,i)
$$
is a continuous group isomorphism with continuous inverse,
`centralizerEquiv`. These are the two identifications used to transport
one torus measure in the orbital difference in T. Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1),
using the matrix of (2.2.1) (`singapore-endoscopy-beyond-2024`, PDF
pp. 71–72 for the orbital integrals, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

For compactness the proof identifies the image in matrix space with
the image of the fibre $Q^{-1}(1)$ of the [proper quadratic norm](ProperOrbit.md)
under $(s,t)\mapsto\left(\begin{smallmatrix}s&t\\dt&s\end{smallmatrix}\right)$.
The reverse inclusion uses invertibility of any element of unit norm.
For the second embedding, `dilate` scales the upper and lower off-diagonal
entries by $u$ and $u^{-1}$ respectively. Its continuity, multiplicativity
and cancellation by the opposite scaling follow entrywise. Thus
`orbitHom_range` follows in both cases from the [commutant calculation](RegularProof.md).
Restricting the codomain gives a continuous bijective homomorphism, whose
inverse is continuous by compactness and Hausdorffness.
