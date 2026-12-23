# The ordinary equation from heredity and comparison along a line

`OrdinaryLineStatement` gives sufficient hypotheses for `SignedSource.Ordinary`
in `SignedPlaceActionStatement`. It concerns the ordinary right hand side
of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Theorem 1.8.1(1), p. 27, as used
in Appendix D.2, pp. 181–182. This is a conditional nonarchimedean
reduction. The ingredients are heredity in §2.1, pp. 34–35, the
coefficient and normalizer comparison of Proposition 2.1.7, p. 38,
§§2.2–2.3, pp. 39–42 and §2.5, pp. 44–48, and the change of pinning in
(S1′), §2.6, p. 51.

Fix the signed source of a table place $P$, with second countable ambient
group, and a subgroup and character $(U,\chi)$. Assume that every residual
packet occurrence has at most one independent functional for the residual
datum. This assumption matters for full orthogonal groups. Lemma 2.1.1(b),
p. 34, allows two when restriction is reducible.

`OrdinaryCells` requires Bruhat heredity geometry and smoothness for
every inducing occurrence. There are two possibilities.

* Use the full group and take $H$ equal to the whole group.
* Use the identity component $H=P.H$, containing the parabolic and $U$,
  together with a complementary coset represented by an involution which
  preserves $(U,\chi)$. Use the restricted parabolic and character on $H$.

No count of the generic residual classes is prescribed. The chosen $H$
also constrains the long representative in the line calculation.

Choose a permutation $e$ from the root coordinates to the table coordinates.
The table's permutation $p$ becomes $e^{-1}pe$. The sign on the source $i$
is the flip on the target $p(e(i))$, as in the action on Levi points in
`GeneralLinear.Twists.conjugate`.

For every class and every nonzero inducing Whittaker functional $\omega$,
assume a generic realization with lift given by the prescribed residual
shift of the table lift. `RegularLine` requires the following data there.

* A family of Jacquet evaluations with meromorphic and regular evaluations
  as in `Lift.LineEvaluations`, based at the given inducing representation
  and the actual normalized operator at zero. Its subgroup, character and
  functional agree with $U,\chi,\omega$.
* Arthur factor decomposition along the line, transport of the Euler
  weights under the signed permutation, an enumeration of the inversions
  without repetitions, the pinned comparisons near a point of the continuation
  set, and the prescribed rescaling near zero. These are the hypotheses
  of `PairAssembly.PinnedLine.whittaker`.
* The source long representative belongs to the compact subgroup and to
  $H$. The parabolic and integration domain are closed, the cell map is
  an open embedding, the restricted character has open kernel and the
  inflated representation is smooth. The target value at zero is also a
  continued Jacquet integral on this cell with $\omega$.

Then every induced class admitting a nonzero $(U,\chi)$-functional admits
such a nonzero inducing functional and `TableEquationData`. In particular
the normalized operator satisfies the ordinary Whittaker equation. Its
source has a nonzero continued functional on a line in the first case, or
the dimension bound two and the requisite component geometry in the second.
The statement leaves the construction of the cells and of the analytic
families as hypotheses. The exceptional equation with left translation
by an exterior element has a different right hand side.
