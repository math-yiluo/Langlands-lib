# The determinant sign in the Whittaker product

`Langlands.Endoscopy.TransferFactor.Whittaker.normalizedProduct` proves
[`NormalizedProductStatement`](WhittakerProduct.md). At a matching pair
$(\gamma_H,\gamma_G)$ with $\gamma_G$ strongly regular and the stated
admissible choices, the two ordinary Whittaker factors satisfy
$$
  \Delta_D^\lambda(\gamma_H,\gamma_G)\,\Delta'_\lambda(\gamma_H,\gamma_G)
    = \det(V)(-1)\,\Delta_{IV}(c)^2.
$$
Here $V$ is the difference of the complexified character lattices of the
splitting tori, in the order $G$ minus $H$. Both factors use the same
[local constant](WhittakerArtin.md) $\eta=\varepsilon_L(V,\psi)$, as in
Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §5.5, (5.5.1)–(5.5.2), pp. 15–16.

## The two normalizations

`normalizedProductOfUnnormalized` equips the field of the extension $E$
with the local field structure from `fieldData` in the $p$-adic common
closure. The [normalization predicates](Whittaker.md) give the two values
at the chosen pair. The $D$ factor uses $c$ with both $c$ and `c.invChi`
admissible. The prime factor supplies `IsInverseDatum D D'` and uses a
choice $c'$ admissible for $D'=(H,s^{-1},\xi)$. Thus the inverse $\chi$-data
and the inversion of $s$ enter different parts of the calculation.

Regrouping the complex factors gives
$$
 (\eta\,\Delta_{D,0}(c))(\eta\,\Delta_0(D',c'))
   = \eta^2\bigl(\Delta_{D,0}(c)\,\Delta_0(D',c')\bigr)
   = \eta^2\Delta_{IV}(c)^2.
$$
For the second equality the lemma applies `Weil.DeltaZeroDPrimeProductStatement`
with the inverse datum, the fixed transfer data and all three admissibility
witnesses. `normalizedProduct` supplies this comparison by
[`Weil.deltaZeroDPrimeProduct`](WeilDPrimeProductProof.md).

## The common scalar

The first conclusion of [`Whittaker.epsilonSign`](WhittakerSignProof.md)
gives $\eta^2=\det(V)(-1)$ in $\mathbb C^\times$ for the same continuous
Weil map, reciprocity family, system of local constants, additive character
and self-dual measure. This is the square formula of Kottwitz and Shelstad,
*Foundations of twisted endoscopy*, §5.3, p. 65. The determinant here is
the character of $E^\times$ obtained by reciprocity. `Units.val_pow_eq_pow_val`
transports the square to $\mathbb C$, giving the claimed product.
