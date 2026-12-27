# Unitary traces in ordinary source coordinates

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3(a),
pp. 56–57, uses rapid decrease of local unitary traces on heights
modulo central heights. Cuspidality comes from §3, Proposition 3.1(a),
pp. 29–30 and 33–34. Compare the central averaging convention in
Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2 after (1), pp. 957–958, and the argument
of VIII.4.4, pp. 975–978. This module gives the local deduction
in the ordinary source chart of `ValuationLattice`.

## Coefficients

Let $L$ be the chosen lattice of the rational valuation image of a
nonarchimedean local source group $M$. It is discrete by the integer
span theorem for the coordinate basis. For a subgroup $Z$ of $M(F)$,
`sourceQuotient` is $L/H(Z)$, where $H$ is the linear height. The
image is taken as it stands, so the quotient can have torsion.

For an admissible representation $\pi$ and a centrally equivariant
almost compact test $\varphi$, `sourceTrace` applies the distribution
character with the source Haar measure to one compact slice for each
coset. If $Z$ acts on $\pi$ by the prescribed character, then for
every $l\in L$ the result satisfies
$$
  a(\bar l)=\operatorname{tr}\pi(\varphi_l).
$$
Indeed `distribution_translate` and the equivariance of $\varphi$
cancel the two character factors in `quotientCoefficient_apply`.
This proves `sourceTrace_mk`. For a rapidly decreasing $a$,
`sourceTrace_moments` gives the absolute summability of
$a(x)(1+\|x\|)^k$ for every natural number $k$ by `quotient_moments`.

## Decay of the trace of the defect

`rapid_source_trace` assumes characteristic zero and the identity
ambient twist on $M$. Let $\pi$ be admissible, irreducible and
unitarizable with the specified action on the central subgroup $Z$.
Take as input a central compact orbital class with the exceptional
vanishing conditions. Assume that the orbital values of $\varphi$
on the designated regular set agree with the central weighted
defect $I^E-I$ for this input.

The hypotheses include an ordinary realization of the defect,
the weighted slice identities, the central section and class filter
conditions, and compatibility of central characters, measures and
translations for averaging. The comparison classes must be
periodizable, including the height estimates for matching forms.
Assume descent laws, lower orbit parameters and proper descent
diagrams for the normalized source restrictions. Finally the
distribution character is assumed to lie in the span of
`twistedForms` modulo the annihilator of `sourceCuspidalTests`.

The proof applies `rapid_of_properDescent` with `sourceFamily`.
The common regular evaluations separate by `sourceFamily_separates`.
By `sourceFamily_kernel` the constant-term kernel is precisely
`sourceCuspidalTests`, so the specified expansion applies and
`sourceCuspidalTests_stable` supplies invariance under the full
centre. Only the subgroup $Z$ needs compatible centralizer measures
for `ordinarySource_translation`. Finally `valuationChart_central`
supplies a nonzero multiple of every height coming from the full
centre. This proves rapid decrease of $a$ in the quotient norm.
The character expansion and the analytic estimates on the comparison
classes remain inputs to this deduction.
