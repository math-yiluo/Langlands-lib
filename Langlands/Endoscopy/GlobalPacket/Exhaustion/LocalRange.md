# Range conditions for local Hecke operators

`LocalAction.fixed` is the linear subspace fixed by a given subgroup.
`LocalRangeStatement` uses `LocalActionStatement` and a left Haar measure
on a second countable Hausdorff topological group with its Borel structure.
It gives three consequences for strong integrals.

* A test invariant on the left by $K$ has image in the fixed subspace.
* When $K$ is measurable of volume one, its indicator is integrable. The
  integrated operator is zero if there are no nonzero fixed vectors. If the
  fixed space is spanned by the distinguished unit vector $u$, the operator
  sends $y$ to $\langle u,y\rangle u$.
* Suppose $K$ is compact and `Langlands.Archimedean.IsAdmissible` holds,
  so that each continuous finite-dimensional matrix representation has
  finite-dimensional intertwiner space into the action restricted to $K$.
  Fix a finite-dimensional space $V$ of functions on $K$. All continuous
  compactly supported $f$ such that $k\mapsto f(k^{-1}x)$ lies in $V$ for
  every $x$ have their operators mapping into one finite-dimensional subspace.

These are internal local criteria for the restricted Hecke tests used in
Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46,
and Mok, arXiv:1206.0882v5, §2.5, pp. 34–35. The statements leave open the
identification and admissibility of individual packet representations and
which of their fixed spaces are lines.
