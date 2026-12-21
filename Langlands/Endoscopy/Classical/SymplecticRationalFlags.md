# Symplectic cocharacters for isotropic coordinate flags

Let the positive cuts of a flag in a symplectic space of dimension \(2n\)
be \(e_1<\dots<e_r\le n\). In the antidiagonal basis take the integer
labels \(\ell\) of `SplitBC.cutLabel`, increasing from \(-r\) to \(-1\)
on the first \(r\) blocks, zero on the middle block and reversed with
opposite signs on the other half. The middle block can be empty.
`SplitBC.Symplectic.flagHom` uses weights \(-\ell\) on the diagonal.
Thus an entry from column \(j\) to row \(i\) acquires a factor
\(t^{\ell(j)-\ell(i)}\) under conjugation. This gives the upper block
orientation. The construction allows no cuts, including when \(n=0\).

## Point comparison

* `SelfDualBlocks.diagonal_membership` works in the general linear group
  over a field for any increasing (weakly monotone) integer label. It
  transports the diagonal cocharacter criteria along the global sections
  isomorphism. Nonnegative, zero and strictly positive exponents give,
  respectively, the allowed blocks of the parabolic, of the Levi and of
  the difference from the identity in the unipotent group.
* `label_embedding` computes the composite of the torus cocharacter with
  the symplectic embedding on arbitrary test schemes over the field. In
  paired coordinates the second diagonal entry is the inverse of the
  first, so the self-duality relation gives the required weights after
  reindexing.
* Over a finite extension of \(\mathbb Q_p\), `flag_membership` pulls
  back the three dynamic subgroups along this closed immersion. Under
  `Symplectic.realization` their points are precisely `P`, `M` and `N`
  of `SplitBC.standardParabolic`. By `SplitBC.flagStabilizerStatement`,
  `mem_flag_iff` then identifies the parabolic with the stabilizer of
  every indicated initial coordinate space.

## Source and scope

The matrix and flag conventions follow Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17,
Appendix A.3 p. 140 and Appendix C.1 pp. 165–166
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The scheme and point comparisons are internal deductions for the connected
symplectic model. These results do not classify maximal parabolics.
