# Removing a leading toral term from the Lie discriminant

`Langlands.Endoscopy.Weighted.leadingDiscriminant` proves
[`LeadingDiscriminantStatement`](LeadingDiscriminant.md). Write
$R'=\texttt{remainingRoots}\ R\ Z$ for the roots in $R$ on which the
leading coefficient $Z$ vanishes, and $L=R\setminus R'$. For the rational
Lie elements $a,b$ with the given toral coordinates, the formula is
\[
  |D_G(a)|_F^{1/2}=q^{-r\,\#L/2}\,|D_H(b)|_F^{1/2},\qquad q=\#k.
\]

## Root values

For $i\in R'$, `LeadingPair.eval_remaining` uses the centrality condition
on the lift to give $(Z_0+X_0)(\alpha_i)=X_0(\alpha_i)$. The regularity
hypothesis on the remainder makes this value nonzero.

For $i\in L$, the value $Z_0(\alpha_i)$ belongs to the piece of depth $r$.
Its reduction is $Z(\alpha_i)\ne 0$, so `GradedField.ker_reduce` rules out
valuation strictly greater than $r$. The deeper term $X_0(\alpha_i)$ has
strictly larger valuation. `AddValuation.map_add_eq_of_lt_left` therefore
gives valuation $r$ for the sum in `LeadingPair.val_lost`. This finite
valuation implies nonvanishing, completing `LeadingPair.regular_add` on $R$.

## Determinants and orders

`InToralCoordinates.discriminant` computes the image of a ground-field
Lie discriminant over the coordinate field. The scalar extension and
conjugation formulas in [ToralDeterminant](ToralDeterminant.md) reduce the
calculation to the toral vector via the Lie algebra equivalence for base
change. `GeometricLie.discriminant_toral` evaluates its determinant modulo
the kernel. The root identity in `LeviCoordinates` identifies each linear
factor with the corresponding evaluation of the toral point. Reindexing by
`LeviCoordinates.index` gives exactly the product over the specified set.
This argument applies separately to the two pinnings, with root sets $R$
and $R'$, and needs no embedding of the groups.

Apply this calculation over the separable closure of $F$. The inclusion
of the tame field preserves nonvanishing, so both products and both
rational discriminants are nonzero. `val_prod_shift` splits the product
over $R$ into the product over $L$ and the common product over $R'$.
`TameGrading.val_eq` transfers the valuation $r$ of every lost factor to
the valuation on the separable closure normalized over $F$. Induction on
the finite set in `val_prod_const` gives the contribution $r\,\#L$,
including zero for the empty product.

Finally, `sqrt_abs_shift` restricts the two valuations to integer orders
$n$ and $m$ over $F$ using `algebraicExtensionAddValuation_base_of_ord_eq`.
Their relation is $n=r\,\#L+m$. The field frame identifies the residue
cardinality with $q$, so `residueNormalizedAbsoluteValue_of_ord_eq` gives
absolute values $q^{-n}$ and $q^{-m}$. Taking square roots and adding
real exponents yields the stated multiplier.
