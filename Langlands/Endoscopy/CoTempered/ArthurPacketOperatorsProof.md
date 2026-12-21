# Transport of the unpaired operator laws to packet sections

`arthurPacketRealized` proves the three laws for the specific translated
operators `GenericRealization.translates Z`. The proof first works with
one inducing representation in a parabolic model. Write $Q_a=t_a^{-1}Dt_a$
for the pullback by the representative $t_a$, and $N_a(\pi)$ for the
normalized operator on the induction of $\pi$.

* For the unit, `arthurLifts` gives the identity representative and scalar
  one. Rewrite the evaluation by `Z.normalized_eq`, apply
  `normalizedIdentityOn` with the same-Levi identity, then use the
  evaluation formula for `toD`.
* For the product in order $a$ then $b$, `arthurLifts` supplies the
  comparison of the lifts with the lift of $ba$ and the equality for
  scalar-weighted translations. Apply `normalizedProductOn` with this
  equality, the same-Levi product through $Q_a$ and conjugation for the
  parabolics transported by $t_a$. Section extensionality and
  `Z.normalized_eq` identify the transported output of the first operator
  with the input to the second. Evaluate the resulting equality and use
  `Z.translateOp_apply` for the second operator. The cast in
  `normalizedProductOn` acts trivially on values, giving
  $N_{ba}(\pi)f(g)=(N_b(a\pi)(N_a(\pi)f))(g)$.
* For naturality, use `Z.act_levi` to view $e:a\pi\simeq\pi$ as an
  equivalence in the parabolic model. Under `toD`, inflation of $e$ acts
  pointwise. Apply `arthurSectionNaturality` at $t_b^{-1}g$ with the
  regular values on the same line for $a\pi$ and $\pi$. Linearity of $e$
  moves the common scalar $\kappa(b)$ across the equality.

The transport follows the section identifications of
`Classification.GenericRealization`. Only the indicated same-Levi maps
enter the argument. Naturality uses regularity on a shared line. The
factor formulas in `ArthurOperatorData.factors` specify its normalization.
The lift calculation uses the formula for $\kappa$ in `ArthurLifts.values`
directly, without needing to evaluate the line factors again.

`arthurPacketOperators` proves `ArthurPacketOperatorsStatement` by applying
the result to each class and supplying the translated operators as witnesses.
Co-temperedness restricts the presentations in the statement. The argument
uses the supplied realizations and operator data for each class. Adjoining
the separate hypothesis `ExtensionMultiplicative` for every class gives
`PacketCoordinates.Normalized`.
