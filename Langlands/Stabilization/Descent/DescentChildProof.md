# Eligibility and transport for a central child

`DescentChild.eligibility` proves `DescentChild.EligibilityStatement` for a
prescribed pair above a fixed auxiliary occurrence. The argument uses the
chart hypotheses of `DescentChild` at the same `V` throughout. It provides
the two tests of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.5.3, p. 817, in the situation of VII.9.7, pp. 931–932.
Here the parent already satisfies `GoodLevel` at `V`. The proof applies
to the given `q` before any choice of a triple or chamber normalization.

## The level

By `Pair.same_class_at_centre` the norm of the child class is the parent
class. Indeed the torus values agree and every cocycle discrepancy belongs
to the full parent Weyl subgroup. `level` then verifies the four tests of
VII.1.6, pp. 760–761, at the omitted finite places.

* For (nr1) and (nr2), `descentRootPlaces` with `parameterPlaces` gives
  the child root tests from the parent ones.
* For (nr3), the criterion in `OutsideChanges` gives integrality from
  `GoodLevel` at the parent. The localized norm commutes with restriction.
  The equivalence of integral torus tests in `LevelChart.Compatible.tests`
  thus gives integrality at the child, as in VII.1.7 (3), p. 765.
* For (nr4), VII.1.7 (4) goes from child to parent. Here the restricted
  pair itself supplies the child witness. Its cocycle is trivial because
  both `q.omega` and the shift of restriction are trivial. In particular
  every inertia value lies in the local centralizer Weyl subgroup.

Applying the criterion at the child now gives `GoodLevel`, including a
point in the specified level with the required parameter at each place.

## The representative and its centralizer

Every Weyl element fixes the child's torus value. Transport its action
through the injective torus change and use `Chambers.fixed` at the parent.
`Pair.mu_of_class_eq` then identifies the torus value of the pair read on
the stable orbit of any representative with this parameter. For an origin
presentation `(1,e₀)`, the fibre rule of VII.1.1 reduces any presentation
to `(z,z⁻¹ • e₀)` since the pinned action is trivial. The two factors
cancel by translation of the origin. The resulting geometric point `b`
satisfies `b θ(g) = g b` for every geometric `g`. Untwisting the transporter
equation shows that the point read in the chart is `b`. A stable
transporter from that point to the given representative fixes `b` too.
In particular this applies to the actual `epsilon` stored in `E.D` by
its `parameter` equation.

All geometric points thus belong to the full centralizer. Equality of
morphisms on geometric points gives the identity for the twisted adjoint
action. The fixed subgroup functor is the whole group, so its closed
representative maps isomorphically to the ambient group. The inverse
factors through the identity component by connectedness of the ambient
group. This identifies the model inclusion, including its given
`identify` isomorphism, as an isomorphism. Take a split component of the
model group by `splitComponentStatement`. Postcomposition with this same
inclusion gives a split component of the ambient group by
`IsSplitComponent.comp_iso`, as required by `Elliptic`.

## The diagonal witness

`diagonal_at` makes the local point explicit when `R.RationalPlaces` is
also supplied. For the child, take `D = E.D (E.child (.inl j)) q.classOf`
and apply the lemma to `D.epsilon` and `q.classOf`, using `D.parameter`,
`central` and `level`.
The proof identifies the projection of the rational diagonal with base
change of the point, using the composition of the two coefficient maps.
Base change preserves the trivial adjoint action. The resulting stable
orbit is a singleton since every geometric transporter fixes the point
and extension to the algebraic closure is injective. The injection `R.chi`
therefore identifies any level witness with this very localization. For
any family of adjoint-conjugate levels, `adjointClasses` supplies
witnesses with the same local parameters by the level invariance used
in VII.3.2 (4), p. 789. Thus at each omitted place the original witness
and the conjugate-level witness both equal the point supplied by
`RationalPlaces`, independently of the family. Only this identification
with the diagonal uses `RationalPlaces`.
