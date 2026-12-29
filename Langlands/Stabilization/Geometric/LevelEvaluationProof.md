# Proof of the evaluation formulas

`levelEvaluation` proves `LevelEvaluationStatement`. The calculation is
motivated by Arthur, *A stable trace formula I. General expansions* (2002),
§10, pp. 137–141, with (2.8) on the invariant side and (10.11) on the
inductive stable side. The level differences themselves use the hypotheses
of `LevelFormsStatement` from §§7–8 and the beginning of this calculation.
The registered source is `arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.

## Choosing the threshold

Fix $f$. In the extended domain $E$ take the set $T$ of indices $x$ for
which the relevant basis evaluation $v(x)$ is nonzero. By `localization`
the locus of each such index meets the support of $f$. This support is
bounded, so discreteness makes $T$ finite. In `levelEvaluation` take the
intersection of the eventual coefficient identities just over $T$. This
choice is independent of the constant terms.

## Changing summation order

For one Levi, let $R(x,y)$ be the restriction matrix, $c(y)$ its coefficient
row after summing over unramified classes, and $z(y)$ the evaluation on the
constant term. The key property is
$$c(y)\ne 0\quad\Longrightarrow\quad
z(y)=\sum_{x\in T}R(x,y)v(x).$$
The union over $T$ of the finite row supports contains the support of
$c(y)z(y)$. The lemma `transpose_sum` uses this union to exchange two
finite sums. `weighted_sum` then multiplies by the Weyl ratios, sums over
the finite family of proper Levis and uses the individual coefficient
identities on $T$. Outside $T$ the original sum over $E$ has zero terms.

For the invariant formula a nonzero row has an elliptic product with
nonzero invariant coefficient. Its first factor is elliptic and lies in
the extended elliptic domain by `coefficientRecursion`. All nonzero
coordinates of its induction therefore lie in $E$. The defining constant
term identity and `evaluate_block`, which expands the finite family of
induced distributions by `localization`, give the key property.

## The stable restriction

`endoscopic_constant` obtains the corresponding constant term identity
by expanding the finite transfer row and inducing its ordinary basis
vectors. The union of their finite part supports suffices for the
interchange. The matrix for (10.11) is the endoscopic restriction with
its rows set to zero outside the stable domain $\Delta(G,V,\zeta)$.

A nonzero coefficient row on a Levi has a product with nonzero elliptic
residual. By `coefficientRecursion` and the preimage hypothesis the first
factor $\nu$ belongs to the extended elliptic domain. If its constant term
evaluation is nonzero, the product is admissible by `StableLarge`. The
smaller elliptic vanishing forces the product to be stable, hence so is
$\nu$. When $\nu$ is stable elliptic every nonzero restriction entry in
its column already has a stable ambient index by the definition of
$\Delta(G,V,\zeta)$. The same evaluation argument applies. Otherwise the
constant term evaluation is zero and the entire restricted column is
zero by preservation of stability. This gives the key property in both
cases without dropping the off-domain assertion of (10.11).
