# Changing χ-data on a signed orbit of restricted roots

`ChiOrbitStatement` computes the multiplier of the second term of KS for one Galois orbit together with its opposite. For a root norm value $z$ and any lift $t$ as below, replacing $\chi$ by $\chi'$ multiplies the contribution by $(\chi'_\alpha(t)/\chi_\alpha(t))^e$. The exponent $e$ is determined by the case of the root argument. Such a lift always exists.

## Inputs and arguments

Use the [toral definitions](../TransferFactor/Toral.md) of a-data and two systems of χ-data for a Galois action $\rho$ on an additive group. Take $\alpha$ in the finite set of roots. The element $z\in K^\times$ is fixed by the stabilizer of $\alpha$ and inverted by every automorphism sending $\alpha$ to $-\alpha$. For the application, $\alpha$ represents an indivisible restricted root. KS (1.3.10) allows the same data on a root and its double. The calculation only uses the data at the representative and its negative.

Write $p$ for [rootArgument](../SimultaneousTransfer/Bifactor.md) with type flag $b$, dual norm $s$, norm $z$ and $a_\alpha$. The flag and dual norm select the cases of KS Lemma 4.3.A. `normExponent` uses this table.

| Condition | $p$ | $e$ |
| --- | --- | --- |
| $s=1$ | $1$ | $0$ |
| $s\ne 1$ and $b$ false | $(z-1)/a_\alpha$ | $1$ |
| $s\notin\{1,-1\}$ and $b$ true | $(z^2-1)/a_\alpha$ | $2$ |
| $s=-1$ and $b$ true | $z+1$ | $1$ |

Use $s^{-1},z^{-1},a_{-\alpha}$ and the same flag to form $m$. Assuming $p\ne 0$, the statement gives $m\ne 0$, membership of both arguments in the root field units, and $p=z^e m$.

## Signed orbits

For distinct opposite orbits, `signedOrbitValue` is $\chi_\alpha(p)\chi_{-\alpha}(m)$ and `IsOrbitLift` requires $t=z$. For a symmetric orbit, the contribution is $\chi_\alpha(p)$ alone. The lift is then any root field unit satisfying $t=z\sigma(t)$ whenever $\rho(\sigma)\alpha=-\alpha$. The ambiguity in the lift lies in the units fixed by the stabilizer of $\{\alpha,-\alpha\}$, where the two characters have identical quadratic restriction.

This is an algebraic calculation over a field extension, without a continuity assumption. It isolates the root part of the change in KS (4.6.3). It does not compute the variation of the admissible embeddings or use the conclusion about cancellation in the 1999 product.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 p. 16 (1.3.10), §4.3 pp. 35–37 Lemma 4.3.A (4.3.2)–(4.3.4), and §4.6 pp. 47–49 for the change (4.6.3) on signed orbits.
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.2 and 2.5 for the a-data and χ-data conditions used on the root field.
