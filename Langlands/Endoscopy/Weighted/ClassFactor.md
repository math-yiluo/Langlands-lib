# The group factor after moving the Levi representative

This is the transfer part of the comparison in Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §5.4 (5), p. 154. It uses the absolute
coefficient with the conventions of Mœglin–Waldspurger I.6.3 as implemented
by `mwAbsoluteAt`. The determinant scale and the divisor for the components
of the centralizer belong to the matching row, outside that coefficient.

## Moving the row

For a surviving twist and rational Lie class $q$, `SurvivingClasses.source`
is the original twisted Levi representative right conjugated by $g_q$ in
the Levi. Its image in the ambient space is the descent point $\varphi(q)$.
`ClassDescent.moved_value` applies the conjugation law of the row to obtain

$$
 U(\delta',\operatorname{source}(q))
 =\operatorname{scale}\,\omega(g_q)\,\Delta_{\operatorname{label}(q)}/n_q.
$$

Here $n_q$ is `SurvivingClasses.index`. The proof uses the presentation of
the original diagram, containment of its centralizer in the Levi and
invariance of the index under inclusion and conjugation. `Neutral` identifies
the image of the neutral subgroup at the moved point with the subgroup used
in this index. Under this identification `moved_factor` compares the moved
row with its formula at any matching diagram. Cancelling the common nonzero
scale and index gives `ClassDescent.factor` as the adjoint factor times the
source lift divided by the target lift. `UnramifiedLift.lift_eq` identifies a
lift normalized to one at a specified origin with the corresponding extension
in the absolute coefficient.

## The factor at a refined class

`ClassFactorStatement` states the `FactorExpansion` equality for one twist
$y$ and one weight summand $L$. It takes an `OrbitExpansion` of the points,
its `CharacterDiagram`, a regular root product, and the following geometric
identifications.

* The inclusion used by the character diagram is the Levi restriction of
  the map defining the transporters, and the ambient character restricts to
  the matching character.
* The included exponentials are the given descent points. For each such point
  a matching diagram realizes the adjoint factor by the root unit times the
  inverse pairing at the pinning transported by a geometric Lie transporter.
* The Lie row is evaluated by the given `LieOrbitFactor` through the map of
  Lie points, equivariant on the embedded simply connected coordinates.
* The common multiplier $\kappa_y$ is the absolute coefficient at the base
  divided by the base Lie factor.

The conclusion is
$\omega(a)\,\operatorname{factor}(y,q)=\kappa_y\Delta_L(c)$,
where $a$ is the transporter for the refinement of $q$ and $c$ is its actual
row label. `ClassDescent.points` specifies its Lie point using the inverse of
$a$. This formulation allows a separate geometric calculation of the base
multiplier. It neither assumes its triviality nor constructs the torus diagrams.
