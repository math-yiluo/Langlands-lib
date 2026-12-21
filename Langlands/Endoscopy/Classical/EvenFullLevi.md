# Topological Levi coordinates for the full even orthogonal group

These are derived constructions for the parabolics of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.2 p. 17 and
Appendix C.1 pp. 165–166 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Work in the matrix group `ClassicalTits.Even.fullPoints m d` of the form
$H^m\perp\langle 2,-2d\rangle$ over a finite extension of $\mathbb Q_p$.
The rank parameter $m$ may be zero. `FullLevi.chart` uses `fullComparison`
to identify the rational isometries with this matrix group. `onLevi` restricts
it to the Levi of any standard flag. `isClosed_fullM` takes the preimage of
the closed conjugate block diagonal subgroup of the general linear group.

Let $c$ be the common cuts of the flag, $l$ their last endpoint (zero if
empty), and $D$ the product of the GL groups of their successive widths.

* `stableProduct` gives a topological group isomorphism
  $D\times\mathrm O_{2(m-l)+2}^d(F)\simeq M$ when there is no wing or
  $l=m$. Its matrix entries are those of `blockAction` on basis vectors.
  `component` identifies membership in the ambient special orthogonal group
  with membership in the smaller special orthogonal group. `reflection` maps
  the reflection on the smaller group with all GL coordinates trivial to
  the ambient reflection. In particular the residual group for $l=m$ is
  the full binary group, including when a split wing was specified.
* `wingProduct` takes either root $r$ of $d$ and $l<m$. It gives the
  topological isomorphism $D\times\mathrm{GL}_{m+1-l}(F)\simeq M$
  in the form of the product indexed by `c.finish`. Its entries are those
  of `wingAction` for that root. The entire parabolic in this case lies
  in the special orthogonal group by `fullP_le_special_full`.

The algebraic maps come from `EvenOrthogonal.blockLevi` and
`EvenOrthogonal.wingLevi`. The paired action is continuous by its finite
sum formula in the entries of the matrices and their inverses. Evaluation
of the residual isometry on a fixed vector is continuous by matrix
multiplication in the coordinates of `chart`. These checks give continuity
on matrix entries, and inversion gives the same for the inverse matrices.
The source is sigma compact, using the closedness of the smaller isometry
group in GL in the stable case. The target is locally compact by Levi
closedness. The open mapping theorem for topological groups now gives
continuity of the inverse isomorphism.
