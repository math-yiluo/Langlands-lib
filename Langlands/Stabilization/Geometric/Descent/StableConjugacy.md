# Stable conjugacy of semisimple parts

Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), §1, pp. 13–15, uses stable classes of
semisimple elements in the central quotient at the places of $S$ and over
$F$. We use Kottwitz, *Rational conjugacy classes in reductive groups*
(`kottwitz-1982-rational-conjugacy-classes`), §3, pp. 788–789, specialized
to **semisimple** elements of a connected reductive group $G$ over a
characteristic-zero field $F$.

`StableConjugate hG x y` is the following test on sections. There must be a
$g\in G(\bar F)$ with

$$
g^{-1}xg=y,\qquad g\sigma(g)^{-1}\in C_G(x)^\circ(\bar F)
\quad (\sigma\in\operatorname{Gal}(\bar F/F)).
$$

The element $g^{-1}$ plays the role of Kottwitz's conjugator. The predicate
can be evaluated for any two sections. Its interpretation as Kottwitz's
stable conjugacy requires $x$ semisimple. For a general $x$, his test uses
the connected centralizer of the **semisimple part** of $x$ in the second
condition. Here `geomNeutral` evaluates the range of the neutral inclusion
on $\operatorname{Spec}\bar F$. We reuse the coefficient points and the
extension of sections from `TwistedElliptic.StableConjugacy`.

The lemmas verify that geometric extension is injective with image the Galois
fixed points, by affine Galois descent, and that group morphisms respect it
and commute with the Galois action. The point centralizer evaluated on the
algebraic closure is the usual commuting subgroup, by pulling back the
section along the structure map. This gives `geomNeutral_commute`.

Rational conjugacy implies the test by taking a rational transporter.
Forgetting the second condition gives geometric conjugacy. Conversely, if
the full centralizer is connected reductive, `stableConjugate_iff_isConj`
proves that geometric conjugacy suffices. Applying $\sigma$ to the transport
equation shows that the discrepancy centralizes $x$, and
`ConnectedCentralizer.neutral_represents` identifies that whole subgroup
with `geomNeutral` in this case.
