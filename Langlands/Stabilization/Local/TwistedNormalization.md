# Comparing logarithmic and valuation heights on a twisted Levi

The equisingular integral in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–186, supplies the
uncorrected term on the common regular locus in vol. 2, VIII.1.9(2),
pp. 954–955 and VIII.4.4(4)–(5), pp. 976–977. This comparison reconciles
two presentations of its weight in the Library.

Let $H$ be [parabolic heights in logarithmic units](TwistedRows.md)
and $D$ the [rational parabolic enumeration in valuation units](TwistedArthur.md)
for the same twisted Levi over a nonarchimedean local field of characteristic
zero. `Aligned` requires the following data.

* The embeddings of the Levi agree as scheme maps. The compact subgroup
  of the base chart is the integral subgroup of the model.
* Each chamber of $D$ fixed by the twisted Levi origin occurs in $H$,
  with equality of parabolic subgroup functors. Repetitions are allowed.
* A real linear equivalence $e$ from the volume space of $D$ to that of
  $H$ intertwines the projections, and $dV_H=c\,e_*dV_D$ for $c>0$.

`TwistedNormalizationStatement` asserts equisingularity at every common
regular point and nonemptiness of the fixed chamber set. For each ambient
group element the set of negative projected heights of $H$ equals the
image of the fixed vertices of $D$ under $(\log q)e$, where $q$ is the
residue cardinality. With $r$ the real dimension of the volume space of
$D$, the resulting comparison is

$$
 H.\mathrm{raw}(p,f)= c(\log q)^r D.\mathrm{integral}(p,f).
$$

The power comes from the change in hull volume, as in
[`LocalHeightWeightStatement`](../../Endoscopy/Weighted/ArthurWeight.md).
The common source fixes the quotient measure, character and discriminant.
When `volumeFactor` is one, compatibility of the uncorrected row with
the logarithmic formula is equivalent to the `RegularIntegral` hypothesis
of [the orbital formula](TwistedRealization.md). The comparison leaves
the construction of the parabolic coordinates and the choice of the
relative projection as inputs.
