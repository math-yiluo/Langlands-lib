# Descent of the character attached to a real parameter

For a real torus $T$ put $Y=X_*(T_{\mathbb C})$, using `realClosureEquiv`
to identify the algebraic closure with $\mathbb C$. Write $\sigma$ for
complex conjugation. For an ordinary continuous cocycle $z$ of the real
Weil group in the analytic dual torus, let $d$ be the character of $Y$
represented by $z(j)$. Let $b$ be the character of the complex points
obtained from the restriction of $z$ to $\mathbb C^\times$ as in
[RealNormCharacter](RealNormCharacter.md).

The homomorphism `realCorrespondence` takes $z$ to the continuous character
$\chi$ of $T(\mathbb R)$ determined by

$$
\chi(m(-1)N(y))=d(m)b(y)\qquad(m\in Y^\sigma,\ y\in T(\mathbb C)).
$$

This is `realCorrespondence_apply`. The specializations to signs and norms
are `realCorrespondence_sign` and `realCorrespondence_norm`. The two tests
jointly determine any character by `real_character_ext`.

## Derivation

If $m(-1)N(y)=1$, then $N(y^{-1})=m(-1)$, so
`realNormCharacter_of_sign` gives $b(y^{-1})=d(m)$. Thus the product
character kills the kernel of the [presentation](RealPointPresentation.md).
It factors algebraically by `factor_complex_character` and the factor is
continuous by the quotient map property. Surjectivity of the presentation
proves multiplicativity in $z$ by evaluation on the displayed generators.

By `realNormCharacter_eq_iff`, the norm values recover the restriction of
$z$. The sign values recover $d$ on the fixed lattice. Applying
`real_class_eq_iff` to these two tests proves `realCorrespondence_eq_iff`,
which identifies the fibres with the classes modulo coboundaries.
Finally `realCorrespondence_unitary_iff` uses the boundedness criterion for
$b$ and the fact that every sign has square one. This gives equivalence
between boundedness of $z$ and unitarity of $\chi$.
