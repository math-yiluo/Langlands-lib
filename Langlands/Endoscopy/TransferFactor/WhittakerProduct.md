# The product of the two Whittaker normalizations

`Whittaker.NormalizedProductStatement` states the following consequence of the
ordinary endoscopic conventions of Kottwitz–Shelstad, *On splitting invariants
and sign conventions in endoscopic transfer*, §5.5, (5.5.1) and (5.5.2).
At a matching pair with strongly regular $\gamma_G$,
$$
 \Delta_D^\lambda(\gamma_H,\gamma_G)\,
 \Delta'_\lambda(\gamma_H,\gamma_G)
 = \det V(-1)\,\Delta_{IV}(\gamma_H,\gamma_G)^2.
$$
Here $\det V$ denotes the field character obtained by reciprocity. The
virtual representation $V$ is the difference of the complexified character
lattices of the two splitting tori, in the order $G$ minus $H$
([WhittakerArtin](WhittakerArtin.md)).

## Why this sign occurs

Both [normalizations](Whittaker.md) multiply by $\eta=\varepsilon_L(V,\psi)$.
Thus their product is $\eta^2$ times the unnormalized product. The latter is
$\Delta_{IV}^2$ by the comparison formulated in
`Weil.DeltaZeroDPrimeProductStatement` in
[WeilNormalizationStatements](WeilNormalizationStatements.md).
The square $\eta^2$ is $\det V(-1)$, a sign, by the identity in
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §5.3, p. 65.
Using the reciprocal scalar in the second normalization would lose this sign.

## Quantifiers and choices

The base field is a finite extension in the common algebraic closure of a
$p$-adic field. A reciprocity family, a system of local constants, an additive
character and its self-dual measure are supplied. The same continuous Weil map
in `Weil.IsQuasiSplitTransferData` acts on both lattices. The statement uses
the absolute value supplied for $\Delta_{IV}$ throughout.

For ordinary local data, `IsWhittakerNormalizedD` evaluates the first function
at a choice $c$ for $D$ using inverse $\chi$-data. Both $c$ and `c.invChi`
must be admissible. `IsWhittakerNormalizedPrime` includes the inverse-datum
condition and evaluates the second function at any admissible $c'$ for
$D'=(H,s^{-1},\xi)$, as in the last paragraph of §5.5 on standard endoscopy.
The right side uses the discriminant factor of $c$. The statement compares
functions satisfying the normalization identities on such points. It makes
no assertion of existence of the functions or of the choices.
