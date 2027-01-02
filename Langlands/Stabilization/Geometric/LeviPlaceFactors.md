# Local orbital induction with separate Haar factors

`LeviPlaceFactorsStatement` computes the local measure and the normalized
single-set test for a regular Levi image. This is a derived comparison
for Arthur, *A stable trace formula I. General expansions*, §1, pp. 16–22,
(1.4), (1.6) and (1.7). It assumes the statements `LeviPlaceIwasawa`,
`LeviPlaceDisplacement`, `LeviPlaceCentralizer` and
`ParabolicDisplacement` with their stated inputs.

Fix a `PlaceIntegral` $D$, a source component $i$, a place $s$ and a
Levi point $x$ there whose image $y=j(x)$ is strongly regular. Use Haar
families $P,Q$ and quotient measures $l,k$ at $x,y$ satisfying the
respective `LocalAt` conditions. Write $r$ for the radical inclusion.
The predicate `PlaceIntegral.FactorData` records the following choices.

* The automorphism $\alpha$ on the completed radical satisfies
  $r(\alpha u)=y^{-1}r(u)y$.
* The displacement volume $J>0$ satisfies
  $J (u\mapsto\alpha(u)^{-1}u)_*du=du$ for every Haar measure $du$.
* The Iwasawa scale $a>0$ compares the pushforward of the product of
  the Levi Haar measure, the chosen radical Haar measure and the compact
  probability measure with the ambient Haar measure.
* The centralizer ratio $b>0$ satisfies $j_*\sigma=b\tau$ for the
  included centralizer measures of $P,Q$ at $x,y$.

For all such choices the entire parabolic image is
$$
 D.\mathrm{localMeasure}(i,s,l.\mathrm{image})
     = \frac{Ja}{b}\,k.\mathrm{image}.
$$
There is a unique $t$ satisfying `PlaceIntegral.NormalizedFactor`, which
requires such data with
$$
 t = \sqrt{\mathrm{mulEquivHaarChar}(\alpha^{-1})}\,\frac{Ja}{b}.
$$
This condition on $t$ is equivalent to `D.Sample P Q i s x y t`.
The inverse appears because the parabolic modulus uses conjugation by
$y$, while the displacement uses conjugation by $y^{-1}$. No invariance
of $t$ across distinct ordinary orbits is asserted.
