# Proof of the character and compact representative criteria

`localRowsLaws` proves `LocalRowsLaws` of the module `LocalRowsStatement`:
triviality of the character in the quasi-split inner case, and the
criterion of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.6 and II.1.9, for agreement with the invariant row
by evaluation on compact representatives. The proof is a direct
calculation from the definitions of the module `LocalRows` and the proved
statements `equivariantLaws` (module `EquivariantProof`) and
`sourceStabilityLaws` (module `SourceStabilityProof`).

## The character in the inner case

A `LocalTriplet X` carries a monoid homomorphism `ω` from pinned Weil
classes to characters of the rational points, together with the field
`agrees : ω triplet.a = X.D.ω`. The third component of `Inner` states
`triplet.a = 1`. Rewriting `agrees` with this equality and with `map_one`
gives `X.D.ω = 1`. The quasi-split and geometrically inner components of
`Inner` are not used.

## Agreement of the extension with the row

Fix `M`, a `SourceLevi X M` and `I : InvariantInputs L`. By definition,
`I.integral` is the linear map chosen by `LinearMap.exists_extend` for
`I.row`, which is defined on the submodule `sourceGeom M`. The chosen
extension satisfies `I.integral ∘ₗ (sourceGeom M).subtype = I.row`.
Evaluating at `T` gives `I.integral T = I.row T` for every geometric `T`,
the first assertion of the second conjunct.

## The compact formula

`I.row` is `equivariantWeighted` applied to the orbital chart
`sourceChart X`, the space `V = sourceGeom M`, the index type `I.Λ`, the
almost compact tests of the intermediate spaces `(I.levis l).Y`, and the
data `I.J`, `I.φ`, `I.lower` with the descent hypothesis `I.descends`. The
first conjunct of `equivariantLaws` for these arguments gives, for every
geometric `T` and every compact test `f`,

\[
 I(T)([f]) = J(T)(f) - \sum_{l} I_l(T)(\phi_l(f)).
\]

That conjunct is stated for the compact classes of `sourceChart X`; these
coincide by definition with the classes `X.tests.classOf f`, so it applies
directly. Combined with the previous step, the same formula holds for
`I.integral T`.

## The agreement criterion

The third conjunct of `sourceStabilityLaws M X`, applied to the submodule
`sourceGeom M` and the row `U`, states that `MeasuredAgreement M X
(sourceGeom M) U I.integral` holds if and only if `U T = I.integral T` for
every `T ∈ sourceGeom M`. This removes the coordinate isomorphisms of both
Haar lines from the measured agreement. It remains to show that
equality on `sourceGeom M` is equivalent to the compact formula for `U`.

* If `U T = I.integral T` for all geometric `T`, evaluating at the class of
  a compact test `f` and applying the compact formula for `I.integral`
  gives the formula for `U`.
* Conversely, suppose the formula holds for `U` at every geometric `T` and
  every compact test. Two linear forms on the invariant quotient
  `X.tests.Q` agree if they agree on every class. Every element of this
  quotient is the class of a compact test, by surjectivity of the quotient
  map `X.tests.kernel.mkQ`. At such a class both `U T` and `I.integral T`
  equal the right-hand side of the formula, so `U T = I.integral T`.
