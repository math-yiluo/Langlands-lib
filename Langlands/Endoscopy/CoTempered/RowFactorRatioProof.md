# From row normalizers to monodromy factors

`rowFactorRatio` proves [`RowFactorRatioStatement`](RowFactorRatio.md).
Write \(Y_i,B,B'\) for the associated Artin L-parameters of the given
Arthur representations, and let \(U=\bigoplus_i Y_i\). We use the full
correspondence in its Artin normalization.

## Identifying the smooth representations

The direct sum has character \(\sum_i\operatorname{tr}Y_i\) on the
product of the Weil group with the Deligne \(\mathrm{SL}_2\). Pull the
parameter supplied by `HasParameter` back along the inverse of
`standaloneWeilEquiv`. Its trace is this same sum. By complete reducibility
and `class_eq_of_character_eq` the parameters are conjugate. Transporting
the conjugacy back identifies the class of \(P\) with the image of \(U\).
The same argument for a singleton identifies \(Q,Q'\) with the images of
\(B,B'\), using the same rank identification for both singletons so that
their infinitesimal parameters remain equal.

The duality clause of `GLNormalization.lClassNormalizationStatement` and
functoriality of smooth contragredients now identify \(P^\vee\) with the
image of \(U^\vee\). Only the total ranks of the smooth representations
need to be positive.

## Evaluating one normalizer

Let \(K\) denote \(E\) as a standalone local field and \(D\) the bottom
field in its own closure. For \(T=B\otimes U^\vee\), write \(T_D\) for
the parameter obtained by changing the Weil group first to that of \(K\)
and then to its subgroup model over \(D\).

Apply the factor clause of the same normalization theorem to \(B,U^\vee\)
with the given character and self-dual measure. Transport its automorphic
certificates to \(Q,P^\vee\) along the equivalences above. The L-polynomial
agrees with the prescribed \(L\) by `IsLanglandsPairLPolynomial.eq_of_saturated`.
For the epsilon monomial, `langlandsPairEpsilonUniverseComparison` puts
both certificates in the same universe, where uniqueness identifies their
coefficients and exponents.

On the arithmetic side the L-factor is that of the dual of the tensor
of the geometric Weil–Deligne pairs. Invert the rational-function identity
and use injectivity of the polynomial map to recover the Euler polynomial
\(L\). Compatibility of the Weil–Deligne construction with tensor products,
restriction to the bottom group and the coordinate equivalence between
the two lifts of the standard vector space identify this dual there with
`artinFactorPair` of \(T_D\). Thus `eulerPolynomial_base_of_equiv` gives
the L-value \(L(q^{-z})^{-1}\).

For epsilon, transport the additive character and self-dual measure to
\(D\). Use the two individual restricted duals in the arithmetic epsilon
predicate. Tensor duality identifies their tensor with the same pair of
\(T_D\), so invariance under equivalence gives the full epsilon value
\(\epsilon_e(z)\) certified by the given monomial. By `normalizedGamma_eq`,
the modified gamma factor can be computed with this system and Frobenius.
Consequently
\[
  r_Q(z)=\frac{L(q^{-(1+z)})}{L(q^{-z})\,\epsilon_e(z)}
         =\operatorname{normalizedGamma}(T_D,z)^{-1}.
\]
The same computation applies to \(T'=B'\otimes U^\vee\).

## Cancelling and returning to the common closure

The composite Weil group equivalence `viaBase` preserves the norm,
hence the geometric diagonal and, by norm reversal, the Artin diagonal.
Tensoring by the fixed dual preserves equality of infinitesimal parameters.
Thus the identity matrix intertwines the infinitesimal parameters of
\(T'_D,T_D\). Inverting the order in the quotient and applying
`normalizedGamma_div` cancels the common Weil epsilon unit over \(D\).
This leaves the ratio of the monodromy factors of \(T'_D,T_D\).

To compare each remaining factor with its value in the original closure,
pull the geometric pair back along `viaBase`. The action agrees by the
diagonal identity, and the monodromy agrees because the Deligne root
subgroup is unchanged. Dualize the resulting equivalence. The preimage
of inertia is inertia, the residue cardinalities agree, and the base
geometric Frobenius maps to the chosen parameter Frobenius. Independence
of the lift of Frobenius therefore lets us transport both the Euler
polynomial and the determinant correction on the quotient. This compares
the monodromy factors even when the coefficient spaces use different
universe lifts.

Finally commute the tensor factors. The character of \(U^\vee\otimes B\)
is \(\sum_i\operatorname{tr}(Y_i^\vee\otimes B)\), since the dual character
is evaluated at the inverse. Complete reducibility again identifies this
tensor with the corresponding direct sum. Applying `sumGamma` to both
sums and distributing division over the finite products gives
\[
  \frac{r_Q(z)}{r_{Q'}(z)}
   =\prod_i\frac{M(Y_i^\vee\otimes B',z)}{M(Y_i^\vee\otimes B,z)}.
\]
All these identities use total complex division. No Euler value is
cancelled. The pointwise calculation gives the required punctured-germ
identity without any assertion of holomorphy at zero.
