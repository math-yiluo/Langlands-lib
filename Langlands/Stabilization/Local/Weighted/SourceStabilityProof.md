# Verifying the support and measure criteria

`sourceStabilityLaws` proves `SourceStabilityLaws` of the module
`SourceStabilityStatement`, the coordinate criteria recorded there for the
domains and conclusions of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.10, II.1.16 and III.7.4(1). Each criterion
is verified from the definitions of the modules `SourceStability`,
`StableGerm` and `FiniteOrbits`; the proof does not follow an argument of
the source.

## Regular evaluations have orbital support

The private lemma `eval_support` is the basic step. Let `p` be a regular
point and `S` a set of rational points containing every rational conjugate
of `p`. If a test `f` vanishes on `S`, then the function `weightedOrbit` on
the quotient by the centralizer vanishes identically: it is either the
zero function, when the character is nontrivial on the centralizer, or the
descent of `x ↦ ω(x) f(B.conj x p)`, with `B` the rational twisted space,
which is zero at every coset by choosing a representative
(`descend_mk`). The evaluation at `p` is by definition the
square root of the discriminant times the integral of this function for
the neutral quotient measure, so it is zero. Hence the evaluation at `p`
lies in `onSet S`.

Taking for `S` the rational orbit of `p`, the singleton `{p}` shows that
`S` lies in finitely many rational orbits (`FiniteOrbits`), so the
evaluation at `p` lies in `sourceGeom` (`eval_geom`).

For a `SourceLevi X M` with coordinates `L.L`, the points of `L.L.regular`
are strongly regular points of the Levi source `M` whose images in `X` are
strongly regular, and `regularOrbits L R` is the union of their rational
orbits in `M`. The two support assertions of the first conjunct are then:

* `regularGeom L ≤ sourceGeom M`: a finite witness `R ⊆ L.L.regular` for
  membership in `regularGeom L` gives the set `regularOrbits L R`, which is
  covered by the rational orbits of the finitely many underlying rational
  points of `R`. The same distribution therefore satisfies the definition
  of `geom`, with the ambient regularity of the witness forgotten.
* The evaluation of `M.tests` at a point `p` of `L.L.regular` lies in
  `regularGeom L`, with witness `{p}`: the set `regularOrbits L {p}`
  contains every rational conjugate of `p` in `M`, so `eval_support`
  applies.

## Stable rows

The private lemma `row_eq` expands the linear combination of unit
coefficients `sourceRows`: the stable row at `p` equals the sum of the
evaluations at the representatives `(R.classes p).reps`. By `row_stable`
this row lies in `stableSourceGeom`: each summand lies in `sourceGeom` by
`eval_geom`, and the row annihilates `stableKernel`, which is by definition
the joint kernel of all stable rows, so the row lies in its dual
annihilator `stableDual`. Applying `row_eq` to the class of a test `f`
gives the sum over the representatives of the evaluations, and each of
these is by definition the normalized orbital integral
`X.D.normalized X.d r f`.

## Haar coordinates

`measuredValue M X D I` sends a measured input `t` and a measured test `f`
to `I (distCoord t) (testCoord f)`, where `distCoord` and `testCoord` are
the coordinate isomorphisms, in the chosen Haar measures, for the dual Haar
line of `M` on `D` and for the Haar line of `X` on the invariant tests of
`X`. Both are linear equivalences, hence surjective.

* `agree`: if `MeasuredAgreement M X D I J` holds and `T ∈ D`, lift `T` to
  a measured input and each test of the ambient quotient to a measured
  test; the hypothesis at these lifts gives `I T = J T` on every test.
  Conversely, equality on `D` gives equality of the measured values at
  every pair of measured arguments.
* `stable`: in the same way, `MeasuredStability M X R D I` holds if and
  only if, for every `δ ∈ D`, the distribution `I δ` vanishes on
  `stableKernel`, that is, lies in `stableDual`.

The theorem assembles these lemmas into the three conjuncts of
`SourceStabilityLaws`.
