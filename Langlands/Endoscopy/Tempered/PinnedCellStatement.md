# Pinned comparisons for several inducing Whittaker functionals

`PinnedCellStatement` gives a sufficient condition for the `CommonCell`
hypothesis of the ordinary signed action at a nonarchimedean place. It is
a conditional reduction of the use of Theorem 1.8.1(1), p. 27, in Appendix
D.2, pp. 181–182, of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3. The motivation for
keeping all the inducing functionals is Lemma 2.1.1(b), p. 34. A full
orthogonal representation can have two independent functionals when its
restriction to the identity component is reducible.

Fix a signed source $S$ for a table place $P$, with second countable
ambient group. Take a subgroup and character $(U,\chi)$ and an ordering
$e$ identifying the root coordinates with the table coordinates. Use
`P.rootWord e`, so the sign on a source block is read at the target of
the permutation. Assume the following.

* `S.ConnectedLines` requires at most one independent functional for the
  restricted datum on each admissible irreducible subrepresentation of
  each residual packet restriction, whenever the residual subgroup of
  the datum lies in the identity component. A trivial residual group
  needs no multiplicity assumption. This separates multiplicity within a
  representation from uniqueness of a generic packet member.
* The full parabolic has `Cells` for $(U,\chi)$ and the product datum of
  $S$. These are the Bruhat heredity hypotheses of `InducedWhittaker`,
  including closedness, compact representatives, the character and
  localization hypotheses and `HeredityGeometry`. All inflated inducing
  representations on the parabolic are smooth.
* For each inducing class with a nonzero product functional, choose a
  single generic realization and a lift obtained by left multiplication
  of the table lift by the image of $(1,S.\varepsilon)$. In this realization
  require `PinnedCell` for the actual normalized operator and the whole
  space of product functionals.

In `PinnedCell` the inflated representation is smooth, the parabolic and
integration domain are closed, the map $(p,n)\mapsto p w_0^{-1} n$ for
the cell representative $w_0$ is an open embedding, and the character
on the integration domain has open kernel. For every nonzero inducing
functional $\omega$ take line evaluations of the unnormalized and
normalized operators. They use the same $(U,\chi)$, cell and inducing
functional $\omega$, with the required representation and normalized
operator at zero. The source continues the Jacquet integral with a
subgroup containing $w_0$. The target at zero is also a continued
Jacquet value for $\omega$ on this cell. The lines and subgroups may
vary with $\omega$.

The analytic hypotheses are those of `PairAssembly.PinnedLine.whittaker`.
They include the Arthur decomposition along the line, transport for the
signed permutation, an enumeration of its inversions without repetitions,
pinned rank-one comparisons near a point of the continuation set and
rescaling by the reciprocal Arthur factor near zero. They reflect the
heredity and scalar comparisons of §2.1, pp. 34–35, Proposition 2.1.7,
p. 38, §§2.2–2.3, pp. 39–42, §2.5, pp. 44–48, and (S1′) in §2.6, p. 51.

The conclusion supplies finite residual Whittaker spaces and the ordinary
Jacquet equations on the shared cell for every class admitting an induced
functional. The construction of the rank-one comparisons and the proof of
connected multiplicity one are outside this statement.
