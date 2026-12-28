# A rapid linear trace for the measured weighted defect

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3(a),
pp. 56–57, needs rapid decrease on local heights modulo central
periods. This module treats the correction term under local hypotheses.
It uses the ordinary endoscopic minus invariant convention and the
measured expansion from `TransferDecay`, based on Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.3.6,
pp. 965–968 and VIII.4.4 (6), pp. 975–978. The realization hypothesis
specifies the sign of the correction via `R.difference`.

Let $C$ be the central subgroup of the ambient source and $Z$ its
preimage in the Levi source $M$. For a compact central orbital class
$f$, `sourceDefectLifts` is the set of almost compact tests $\phi$
with prescribed equivariance on $Z$ whose orbital integrals on the
common regular set agree with `sourceWeightedDefect` at $f$.

On the `tests00` subspace with the indicated exceptional vanishing,
`existsUnique_measuredSourceTrace` proves that each such set is
nonempty and there is a unique linear map $c$ to rapidly decreasing
sequences on the valuation lattice modulo the heights of $Z$ satisfying
$$
 c(f)=\operatorname{sourceTrace}(\pi,\phi)
 \qquad(\phi\in\operatorname{sourceDefectLifts}(f)).
$$
Thus `sourceTrace_mk` computes $c(f)([l])$ as the distribution
character of the slice at any representative $l$.

The proof uses the following inputs and steps.

* The measured pair has a realization, an aligned character tower
  representing the ordinary maps and smooth weights at the bottom.
  A full lattice and two span conditions on the forms matching the
  central character give `schwartz_measured_epsilon`. The first span
  uses ordinary traces. The second uses spectral expansions for the
  endoscopic class at each test.
* With the common regular point, measure, subgroup, character, weighted
  slice and filter hypotheses of `SourceWeightedTrace`, the resulting
  bound gives a linear map $d$ to central orbital classes by
  `existsUnique_sourceWeightedDefect`. Surjectivity of the quotient
  provides a lift of $d(f)$. Regular separation in
  `ordinarySourceEpsilon_realizes` shows that every prescribed lift
  has this same class.
* The admissible irreducible unitarizable representation acts by the
  specified character on $Z$. Its expansion modulo the annihilator of
  `sourceCuspidalTests` implies `sourceTrace_kernel`. Compose
  `sourceClassTrace` with $d$. Given the proper descent diagrams,
  `rapid_sourceWeightedDefect` puts the image of this composite in
  `rapidSequences`. Restrict its codomain and use any one lift per
  input to prove uniqueness.

This argument supplies neither the local hypotheses nor the
identification of a global height integral with these coefficients.
