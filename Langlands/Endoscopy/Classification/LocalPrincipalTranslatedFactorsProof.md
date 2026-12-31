# Proof of the factor law on central translates

`translatedFactors` proves `TranslatedFactorsStatement` by applying
`translatedFactors_of_restriction` to `Bifactor.leviBifactor`. The two index
types in this comparison are the translated locus in the product of the
Levi groups and the source contributors of the ambient row.
First, `pairing_eq` shows that a `PairingRestriction` preserves the inverse
pairing. Push the geometric and dual cycles along the supplied maps,
remove the two boundaries by the change laws of the pairings, and apply
adjointness.

For consecutive translates, `CentralTranslation.factor_step` reindexes
the root product by the orbit bijection. The two root products in the
relative factor cancel, and the pairing computation leaves $\chi$.
Consequently $\delta(Tx)=\chi\delta(x)$. Induction on $n$ and the initial
normalization give $\delta(T^n x_y)=\chi^n\Delta_S(y)$ for each initial
pair $x_y$.

Apply the absolute part of `LeviBifactorStatement` on the relation
consisting of $(T^n x_y,\iota y)$. The comparison scalar is one by
the common normalization at one related pair, available because the
index being evaluated witnesses nonemptiness. Thus the ambient value
at $\iota y$ equals the computed translated value.
