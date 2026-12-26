# Full centralizer measures for the inversion twist

The orbital integrals of `Inversion` use integration over the multiplicative
group. This module computes the measure change to the full twisted
centralizer quotient in the same coordinates. The conventions are those of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.1.3
(p. 5), I.2.4 (pp. 34–35) and I.4.11(i) (pp. 95–96). The calculation is
a specialization to the inversion model, with no additional identification
of its data with algebraic group schemes.

## Counting on the stabilizer

Let `dg` be a two-sided Haar measure on a second countable, locally compact
Hausdorff group with its Borel measurable space. `OrbitMeasure.trivial`
uses counting measure on the trivial subgroup and transports `dg` to the
quotient by the trivial subgroup. The count on a singleton is the unit
Dirac measure. For a finite subgroup `H`, `OrbitMeasure.counting` uses
counting measure on `H`. This measure is Haar by finiteness, translation
invariance and positivity on nonempty open sets. The counting case of the
Weil formula supplies the compatible quotient measure.

`OrbitMeasure.trivialComponents` checks compatibility through the
intermediate quotient of `H` by its trivial subgroup. The two trivial
subgroups have the same measure under the canonical identification of
singletons. Transporting counting measure on `H` to that quotient again
gives counting measure, since bijective preimages preserve cardinalities.
Thus the trivial-subgroup Weil formula on `H` supplies the intermediate
formula. `index_trivial` computes the component index as `Nat.card H`.

## Transfer over a nonarchimedean local field

Let \(F\) have characteristic zero and take any Haar measure `dg` on
\(F^\times\), with its Borel measurable space. Commutativity gives right
invariance and inversion is a continuous automorphism. At every \(p\) the
full centralizer has order two. `Inversion.fullMeasure` uses the preceding
counting construction for this centralizer. With \(\pi\) the projection
from the quotient by the trivial subgroup to the full quotient,
`full_projection` applies `centralizerIndex` to give
\[
 \pi_*\,\texttt{trivialQuotientMeasure}(dg)
     = 2\,(\texttt{fullMeasure}\;dg\;p).\nu .
\]

Write \(r=\sqrt{|2|_F}\). `fullOrbital` includes the factor \(r\) and
uses the trivial twisting character in the general quotient orbital
integral. The integral part of `centralizerIndex` gives `full_eq` after
pulling the trivial quotient integral back to the group and evaluating
its descended integrand,
\[
 I_{\rm full}(p,f)=\tfrac12 I(p,f)
   =\tfrac r2\int_{F^\times}f(p x^{-2})\,dg(x).
\]

`full_sum` expands `transform_transfers` by finite character synthesis,
uses the square class of each chosen representative, and absorbs the
index denominator into `fullOrbital`. Every regular row at datum \(\chi\)
therefore has value
\[
 r\sum_{a\in F^\times/F^{\times 2}}
       \texttt{factor}(\chi,\operatorname{rep}a)\,
       I_{\rm full}(\operatorname{rep}a,f).
\]
`transform_full` passes this equality to the point quotient for every
Schwartz–Bruhat test. It obtains finiteness of square classes internally
and uses a finite-support sum so the signature needs no chosen enumeration.
