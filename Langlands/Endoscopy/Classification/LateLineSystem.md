# The ordinary rank-one parents in a simultaneous family

Arthur, *The Endoscopic Classification of Representations*, Proposition 7.2.1,
pp. 397–400, uses local values of quadratic idele class characters at auxiliary
places to distinguish the one-dimensional summands. `LateLineSystemStatement`
is a derived consequence of the isolation and determinant properties formulated
in `Late.OrdinaryAt`. It applies to the output of `LateAuxiliaryStatement` over a
number field $K$ with compact additive adelic quotient. It uses the auxiliary
places in $K$ even when the places have been selected with reference to another
field $E$.

For degrees $m_j$ and Hecke characters $\omega_j$ of order dividing two, suppose
the ordinary families with the prescribed determinants and the two isolated
parents exist at the places in `P.V`. The theorem asserts injectivity of the
characters on `Late.LineIndex m`, the parents of degree one. It also supplies
`Late.OrdinaryLines` on just these indices, allowing larger degrees among the
other parents. Its data are as follows.

* Distinct fixed cuspidal classes of degree one for ordinary duality have actual
  representatives with central character $\omega_j$ and local factors acting
  by $\omega_{j,v}\circ\det$ at every finite place.
* For a geometric reciprocity projection $p_v$ at each finite place, the local
  parameter is an irreducible bounded orthogonal line with trivial Deligne
  action and Weil determinant $\omega_{j,v}\circ p_v$. These last two conditions
  determine it uniquely. `TameFactor ⊥` imposes no wild inertia restriction.
  Triviality on wild inertia is asserted separately at all auxiliary places
  and wherever the local character is trivial on principal units.
* In any ordinary auxiliary family with the indicated determinants at these
  projections, the entire generic label of the sole slot of each degree-one
  parent agrees with the constructed local label. The determinant fixes the
  matrix on a line, so an isolated slot prevents any other such parent from
  having the same global character.

This statement supplies neither lifts of larger parents nor the choice of
packet tables and their comparison maps. The hypotheses concern the isolated
families themselves, without requiring a particular choice of local marks.
