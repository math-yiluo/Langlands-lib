# Traces of the ordinary source weighted defect

Arthur, *A stable trace formula III*, §3, (3.1) and Proposition 3.1(a),
pp. 29–30 and 33–34, and §4, proof of Lemma 4.3(a), pp. 56–57,
use the regular values of the difference of weighted orbital integrals
and the decrease of its unitary traces. Compare Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.2.2,
pp. 957–958, central integrals after (1), and VIII.4.4, pp. 975–978,
in particular (6). The sign here is that of `Twisted.epsilon`.

## Regular values

Work over a nonarchimedean local field of characteristic zero with
identity twists on the ambient source $X$ and the Levi source $M$.
Write $j$ for the map from the Levi chart to the ambient chart, $C$
for a central subgroup of $X(F)$ and $Z$ for its inverse image in
$M(F)$. Fix a unitary smooth character $\chi$ of $C$. The set $S$
of ambient regular indices meets every $C$-orbit. Under compatibility
of the orbital measures with translation, `sourceChart_translation`
combines the ordinary orbital translation law with additivity of the
logarithmic height.

For the input `D` of the weighted comparison, `sourceWeightedDefect`
takes an ambient compact modulo $C$ orbital class $f$ to the function
on regular Levi indices given by
$$
 i\longmapsto (I^E-I)(\mathrm{ev}_i)\big(f_{H_X(j(i))}\big).
$$
Here $I^E$ is `D.E.integral D.stable` and $I$ is
`D.invariant.integral`. The indicated slice uses `centralWeightedRow`,
so the input to the weighted row is an ordinary compact orbital class.

## Descent and trace estimate

Assume $C$ is closed with compact height fibres. A common regular
point identifies $Z$ with $C$ by `sourceLeviCenterEquiv`. Use
corresponding characters $\omega,\chi$ and Haar measures, and assume
the Levi orbital measures also respect translation. Suppose that

* `Twisted.epsilon` satisfies `Realizes` with comparison term $\theta$,
* on the common regular set the difference satisfies `IsWeightedSlice`
  at the indicated height, including simultaneous translation,
* its logarithmic epsilon classes are Schwartz for the forms in
  `matchingForms` for $\omega$ and the given family `temp`, and
* the map to representatives in $S$ carries each exceptional class
  filter to one of the chosen central exceptional filters in the
  sense of `Tendsto`.

Then `existsUnique_sourceWeightedDefect` gives a unique linear map
on the central tests satisfying the exceptional vanishing conditions,
with values in central almost compact orbital classes on $M$, whose
common regular evaluations are the displayed function. Indeed the
cutoff part of `IsWeightedSlice` and `ordinarySourceEpsilon_periodizable`
give periodizability of the transported comparison term. The subgroup
$Z$ is closed with compact valuation fibres and preserves common
regularity. Apply `centralEpsilonDescent_iff` to the transported
realization using the actual quotient by ambient central periods.
The equivalence gives existence and, pointwise in $f$, uniqueness.

For `rapid_sourceWeightedDefect` assume also the descent laws and
proper descent of the two weighted maps for the source family. Take
an admissible irreducible unitarizable representation $\pi$ of $M(F)$
on which $Z$ acts by $\omega$. Assume that on `sourceCuspidalTests`
its distribution character agrees with a finite linear combination
of the twists in `twistedForms` for `temp`. For any central almost
compact test $\varphi$ having the prescribed common regular values,
`rapid_source_trace` now yields
$$
 \sup_{a\in L/H_M(Z)} (1+\|a\|)^k
     |\operatorname{tr}\pi(\varphi_{s(a)})| < \infty
 \qquad(k\in\mathbb N),
$$
where $L$ is the ordinary valuation lattice and $s$ selects a lift.
`sourceTrace_mk` gives independence of that lift. This deduction leaves
the analytic Schwartz hypothesis, character expansion and weighted
comparison hypotheses explicit.
