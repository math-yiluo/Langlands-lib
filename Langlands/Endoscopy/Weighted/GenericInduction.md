# Detection from a principal open subset of the radical

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.7, pp. 199–203, the expansion on the intermediate
Levi uses points of the induced orbit. This module gives a sufficient
condition in radical coordinates for the corresponding restriction on
point tests. It uses induction by duality from I.5.1, pp. 119–120.

## The input at one point

Let $x$ be the source point and $V$ an invariant union of rational
orbits in its induced class fiber. Write $j$ for the twisted Levi
inclusion. `RadicalOpen` supplies coordinates on the radical $U$ with
values in a finite-dimensional vector space $E$ over the local field.
The coordinate map is measurable and sends radical Haar to a measure
absolutely continuous with respect to additive Haar. A basis and a
nonzero polynomial $p$ in its coordinates are supplied, with
$$
 p(\operatorname{coord}(u))\ne 0 \quad\Longrightarrow\quad j(x)u\in V.
$$
For example, in an application one needs a principal open on which
the resulting point lies in the induced orbit. The existence of such
coordinates and of this open is a geometric hypothesis. `RadicalOpen.ae`
uses `ae_eval_repr_ne_zero` to deduce the conclusion almost everywhere.

## Moving the point

For $m$ in the acting Levi, the automorphisms of the radical attached
to $x$ and $mx$ give an automorphism
$$
 e=\operatorname{Ad}(mx)|_U\circ(\operatorname{Ad}(x)|_U)^{-1}.
$$
It acts by conjugation by the image of $m$. A topological group
automorphism sends Haar to Haar, so precomposition with $e$ preserves
almost everywhere membership. Conjugating $j(x)e(u)$ by the image of
$m$ in the right conjugation convention yields $j(m^{-1}xm)u$.
This proves `radical_conj` under invariance by ambient conjugation.

The source action is assumed to give twisted conjugates of $x$ and
ambient twisted conjugation to stay in the target action orbits.
The target fiber has finitely many orbits, hence $V$ is sigma compact
by `sigmaCompact_part`. Continuity of the parameter map makes its
preimage measurable. `ae_inducedPoint` applies the preceding change
of variables at each source quotient point and uses the product
measure criterion for null sets. The compact factor acts by conjugation.

## Application to tests

`ConstantTermRows.test_of_radical` assumes the normalized constant
term identity on the test quotients and the convergence and character
hypotheses of `ParabolicInductionIntegral`. It applies `concentrated`
and then `detected_of_concentrated`. With the usual local topology on
the label spaces and a unitary target character, it suffices to verify
the selected point property on relevant points of $V$. For interval
descent the selected set is `Stages.intervalPoints`. This yields the
test condition of `Stages.IntervalTests` without requiring the point
property on other orbits in the same fiber.
