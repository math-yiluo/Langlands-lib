# Adapted group and Lie denominators

For the comparison in Waldspurger §5.4, pp. 154–155, take one
[preliminary signed denominator](DiagramDenominator.md) $d$ per
representative. The explicit root cases are those in Mœglin–Waldspurger
I.2.2, pp. 32–33. We keep the type 3 change from Waldspurger's erratum
§2, pp. 1–2, in passing to I.6.3(13).

`NormCharacters.adapted` uses group denominator $2d$ for the squared
case and $d$ otherwise. Its Lie denominator is $d$ divided by the
[differential scale](DiagramRootDifferential.md). Thus the effective
denominator in the leading term is exactly $d$. These changes preserve
the sign rules and, for odd residue characteristic prime to the twist
period, the unit conditions. Here the characters come from
[the norm character extensions](DiagramChi.md) and the splitting field
is finite normal with the spectral norm over a characteristic zero
local field, embedded in the separable closure.

Assume the preliminary denominators are units away from inertia
symmetry and the semisimple point has order prime to the residue
characteristic. `adapted_leading` computes the leading product times
the type 3 correction as the product over inertia-symmetric indices
of the characters applied to the following arguments.

| Case | Root norm $+1$ | Root norm $-1$ |
| --- | --- | --- |
| Ordinary | $1$ | $-2/d$ |
| Squared | $1$ | $1$ |
| Doubled | $2$ | $-d$ |
| Omitted | $1$ | $1$ |

Indeed, [ramified reduction](DiagramRamifiedRoots.md) leaves exactly
these indices. Their root norms have the indicated signs by inertia
symmetry. Substituting the denominators into the [two sign formulas](RootResidue.md)
gives the table. The relative torus pairing is a separate term in
[the absolute comparison](DiagramRelative.md).
