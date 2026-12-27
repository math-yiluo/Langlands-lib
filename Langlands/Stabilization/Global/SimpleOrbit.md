# Ambient orbits of block translates

Arthur, *The Endoscopic Classification of Representations*, §2.1,
Corollary 2.1.2, pp. 61–62, compares two actions on a Levi summand of
(2.1.11). Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, Proposition 3.1.1(b), p. 44, (3.1.9), uses
the simple coordinate of a unitary group. `SimpleOrbitStatement` gives
the rational conjugacy calculation on standard block charts over $p$-adic
fields. It applies to arbitrary points of the indicated Levis, in
particular to regular points used in restrictions.

For each width-preserving signed block map $B$ from cuts $c$ to cuts $d$,
read the blocks at the positions specified by $B$. On the exchanged
blocks use pinned inverse transpose, composed with field conjugation in
the unitary case. This is `BlockMap.act` of
[the block coordinates](../../Endoscopy/Classical/TitsBlocks.md).

* In the split symplectic and odd special orthogonal groups the two Levi
  inclusions give conjugate ambient points, keeping the residual point
  fixed after transport along $c.\mathrm{last}=d.\mathrm{last}$.
* In the unitary groups over a quadratic extension there are simultaneous
  charts reading the initial blocks and the middle matrix, with the same
  conjugacy conclusion and the indicated field involution.
* In the even orthogonal case `OrthogonalOrbit` allows conjugation by
  either component of the full isometry group. In the block charts with
  no wing or last cut $m$ for dimension $2m+2$, take a splitting field
  with a root of the discriminant parameter. Either residual action
  `evenResidualAction` is allowed. In wing charts the two roots specifying
  the flags can be chosen independently. The signed maps then act on the
  finished cuts.

This calculation uses the given block and wing charts in type D and
involves no choice of orbital measures. It does not identify the auxiliary
extensions or their multipliers in a specific family of transfer factors.
