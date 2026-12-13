# The radial derivative of a discrete series character

`FullSliceCharacterTest.rightEvaluation_of_discreteSeriesFormula` computes the
right derivative by a central enveloping algebra element $z$ of a local
smooth test representative of the character $\Theta$. Assume the group is
connected, the character satisfies the discrete series formula for $\lambda$
with positive roots $\Delta$, and the representative is conjugation invariant
near the regular compact Cartan point $b$. The derivative there is
$\chi_\lambda(z)\Theta(b)$ for the compact Cartan central character.

This is the radial calculation for the character formula in Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 9.20(a),
printed p. 310. The argument adapts the slice expansion in
`LimitCompactCartanLocalTrace` to a single discrete series character.

Choose a normalizer representative for each compact Weyl element $w$.
On the slice $b\exp Y$ the corresponding numerator character has exponential
factor $\exp((w\lambda-\rho)(Y))$ by its given differential. Identify the
root factors of the denominator with those of the negative letters of the
slice basis. Regularity makes their product nonzero, so division gives a
local finite sum of geometric exponentials. Apply
`rightEnvelopingEvaluation_mul_prod_negativeFactors` to this expansion.
The scalars for the individual summands are all $\chi_\lambda(z)$ by
invariance under Cartan conjugation. Reassemble the formula at $b$ and
cancel the denominator.
