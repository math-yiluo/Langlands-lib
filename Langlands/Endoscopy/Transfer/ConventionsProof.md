# Proof of the nonarchimedean change of conventions

`Langlands.Endoscopy.Transfer.conventions` proves `Langlands.Endoscopy.Transfer.ConventionsStatement` from [Conventions](Conventions.md). The comparison follows directly from the two products and the definitions of the orbital integrals in [Matching](Matching.md). Besides the statement's module, the proof imports `Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives`, for geometric conjugacy of the points of an auxiliary orbit, and `Langlands.Representation.Hecke.TestFunction`, for extensionality and compact support of Schwartz–Bruhat functions. Write $b$ for the prime product before the discriminant.

## Pairing, coefficients and scalar

The renormalized product equals $b^{-1}$ by commutativity. This remains true on the extension by zero because Lean takes $0^{-1}=0$. Inverting the character law now gives the other law in both directions. The coefficients differ by multiplication by $b^{-2}$ on the matching locus and both vanish elsewhere. Changing the scalar from one to $e$ scales the source sum by $e$. Scaling the auxiliary test by $e$ scales the stable orbital integral by $e$, by linearity of integration, and the common nonzero factor cancels. This holds for both pairings.

## Weighted conjugation

For the change of pairing, let $a,v$ satisfy `CompatibleWeights` and put $w=e/\bar e$. Define

$$
Lf(x)=a(x)\overline{f(x)},\qquad Mg(y)=w\,v(y)\overline{g(y)}.
$$

Both maps preserve local constancy and nonzero loci, so $L$ preserves compact support and $M$ keeps the compact set controlling the support of the auxiliary test. The central scaling law for $v$ changes the transformation of the auxiliary test from $\chi^{-1}$ to $\chi$. Division by the multiplying function followed by conjugation gives each inverse, preserving the same support conditions.

At a regular source point $p$, inversion leaves the kernel of $\omega$ unchanged. Thus both quotient integrands vanish if $\omega$ is nontrivial on the stabilizer. Otherwise the source weight law gives

$$
\omega(x)^{-1}Lf(x^{-1}p\alpha(x))
 =a(p)\,\overline{\omega(x)f(x^{-1}p\alpha(x))}.
$$

Conjugation commutes with integration. For the auxiliary orbit, lift a conjugator from the quotient to a rational point of $J$ and extend it to the algebraic closure. This puts each point of the orbit in the geometric class of the base point (`StableRepresentatives.geometricConjugate_iff`). Constancy of $v$ on that class and membership of every stable representative in the class of $\delta$ give the common multiplier $w\,v(\delta)$ on the conjugated stable integral.

Every source representative in the row of $\delta$ lies in its matching locus, where $a(p)=v(\delta)b\bar b$. Since $\Delta_{IV}$ is a quotient of real square roots,

$$
 e\, b^{-1}\Delta_{IV}\, a(p)
 = w\,v(\delta)\,\overline{e\, b\,\Delta_{IV}}.
$$

Thus the source sum has the same multiplier as the target, including for an empty source sum. Cancel this nonzero multiplier and use injectivity of conjugation. The fields of `NormData.CompatibleMeasures` use only the measure data, which `inverseSource` and `inverseStable` keep, and the existence of representatives does not involve the tests, so both are unchanged. Surjectivity of $L$ and $M$ gives the equivalence of existence assertions. For unitary characters and unitary $b$, both weight functions may be one.
