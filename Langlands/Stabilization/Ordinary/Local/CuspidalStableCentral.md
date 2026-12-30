# Stable central deformation on a fixed test

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.3.7(i), p. 289, pair the induced ambient coefficients with
the test by ordinary integration. Part (ii) gives a stable expression
under an additional hypothesis. In III.7.6, pp. 405–406, the proof of
(ii) uses the stable expression on a test with zero stable orbital
integrals. Here we adapt the first expansion to tests with zero Levi
constant term. This permits the argument on cuspidal functions
motivated by Arthur, *A stable trace formula III*, §3, p. 36, without
requiring stable lifts of the ambient coefficients.

Work over a nonarchimedean local field of characteristic zero with a
source Levi $M$ of $X$, a triplet, stable inputs $S$ and system $B$.
Suppose that `S.Equisingular B` holds. Fix a test $f$ in the orbital
quotient of $X$ on which the weighted integral `S.integral B` of each
ambient-regular stable row of $M$ vanishes.
`CuspidalStableCentralStatement` has two conclusions.

* The same vanishing holds on all stable distributions over each
  stable equisingular class.
* Suppose also that $f$ lies in the ambient stable kernel and has
  zero normalized constant term on $M$ for the given descent laws.
  Assume local induction for stability in the chosen domain. At
  every germ centre $D$ of $M$, vanishing holds on the complex span
  of `cuspidalStabilityGenerators` at $D$.

A generator is a stable distribution over the specified fibre
represented by a parameter input $v$. It admits a central chart and
a fixed finite family of intermediate terms. For each test, the
integral on the translated input is equivalent away from the walls
to a function whose germ is the sum of the constant integral at $v$,
the chart's ambient term and the germs of the intermediate integrals.
The definition does not require these generators to span the fibre.
