# Standard parabolics on full even orthogonal matrix groups

`ClassicalTits.Even.FullSystem.standard` and `system` give the classical
parabolics and the comparison data on their determinant-one component
for the full matrix group `fullPoints m d` over a finite extension of
$\mathbb Q_p$. This is a derived application of the parabolic convention
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.2 p. 17 and Appendix C.1 pp. 165–166 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

The family is the range of `fullP` on standard flags. By `maximal_fullP_iff`
each maximal proper member has a unique `FullCut` index. `entry` transports
the Levi, component and closedness data along this identification, and
`entry_cut` recovers the given data at any cut. When $m=0$ the family
has no maximal proper member.

At each cut `levi` uses the matrix subgroups `fullM` and `fullN` and
the decomposition and closed radical from `fullParabolicStatement`.
The radical belongs to SO, and the Levi is closed by `isClosed_fullM`.
`block` evaluates a singleton product of GL groups at the unique
endpoint, whose width equals that endpoint. This yields the following
topological product coordinates.

* For a common cut of size $k$ the product is
  $\mathrm{GL}_k(F)\times\mathrm O^d_{2(m-k)+2}(F)$.
  `FullLevi.stableProduct` detects the determinant-one component in
  the residual group, including the binary plane at $k=m$.
* At either split terminal flag the product is
  $\mathrm{GL}_{m+1}(F)\times 1$, by `FullLevi.wingProduct` for the
  empty sequence of common cuts. `terminal_inside` puts the whole
  parabolic inside SO, so the subgroup of the trivial factor is all of it.

`index` chooses an involution outside SO using `exists_reflection_full`.
The right coset property gives the index-two data. The same choice
belongs to every common Levi (`index_common`), so those parabolics
meet both components (`common_outside`). The component system also uses
openness of the determinant-one subgroup. It imposes no maximality
condition on the intersections inside SO.
