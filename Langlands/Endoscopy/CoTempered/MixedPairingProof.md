# Comparing Aubert packet coefficients with multiplicities

`Langlands.Endoscopy.CoTempered.mixedPairing` proves
[`MixedPairingStatement`](MixedPairing.md). The coefficient comparison comes
from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 4.4.4, pp. 89–91, with the mixed case of §7.6 on p. 135 in view
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof uses the supplied transfer comparison and factor signs. Their
realization by Aubert duality and the normalization of those signs are
inputs to an application.

Write $J$ for the equivalence of labels, $U$ for the additive equivalence
of component representatives, $s_x,s_y$ for the Arthur elements, and
$\epsilon(\pi)$ for the sign of the image of $\pi$. Let
$b(s)=b_+(s)b_-(s)$ be the product of the two factor signs. Write
$X_j(t)=\langle t,j\rangle_x$ and $Y_k(t)=\langle t,k\rangle_y$ for the
pairings evaluated after projection to the respective full quotients.

## From supported tests to coefficients

Fix $s$ and a test allowed at $Us$. In `coefficients`, `Comparison.commute`
expresses the normalized signed source value as a finite sum of products
on matching pairs. Each `Factor.compare` replaces one transformed factor
by its sign times its target connected value. ECR2 at $Us$ identifies the
product of the connected values with the target packet distribution on
the corresponding test. The irreducible character values on those tests
sum to the values on the given test, so the same holds for the distribution
by interchanging finite sums (`distribution_sum`). This yields $b(s)$ times
the target distribution. The group kinds agree, so the two inverse indices
are equal and nonzero and cancel.

`supported_coeff` extends this equality to all tests. Only a full even
orthogonal target imposes a support restriction. In that case split the
test into the component prescribed by $\det(Us)$ and the other component.
The two Arthur elements have determinant zero in additive notation, and
$\det(Us)=\det(s)$. Hence `DetTwist.PacketAction.vanish` applies on the
other component to both shifted sums, using commutation with the signed
image on the source and with the identity on the target. Additivity on the
two pieces gives the equality on the original test.

By `Spectrum.realize_injective`, independence of the full target characters
now gives equality of the two formal character vectors. For any $\pi$,
`image_coeff` evaluates the source vector at $J\pi$. Injectivity of $J$
selects exactly the occurrences labelled $\pi$. Applying the same calculation
with the identity and sign one on the target gives

$$
\left(\sum_{j:\,\pi_j=\pi} X_j(s+s_x)\right)\epsilon(\pi)
 = b(s)\sum_{k:\,\pi_k=J\pi} Y_k(Us+s_y).
$$

## Recovering the counts and the singleton formulas

The sums are `PairedPacket.fiberSum` values. Their norms agree since
$\epsilon(\pi)^2=b(s)^2=1$. Each norm is bounded by the corresponding
multiplicity by the triangle inequality and the sign hypotheses on the
pairings. At argument zero every character takes value one, so the norm
then equals the multiplicity. In `multiplicities` both bounds become useful
because every representative doubles to zero.

* At $s=U^{-1}s_y$ the right sum counts the target fiber, giving
  $m_y(J\pi)\le m_x(\pi)$.
* At $s=s_x$ the left sum counts the source fiber, giving
  $m_x(\pi)\le m_y(J\pi)$.

This includes empty fibers and allows different pairings on repeated
occurrences. If $m_x(\pi)=1$, both fibers are singletons. For the specified
occurrences $j,k$, setting $s=0$ gives
$b(0)Y_k(s_y)=X_j(s_x)\epsilon(\pi)$. For general $s$, expand both shifted
pairings by the character law and substitute this identity. Cancelling
the nonzero $Y_k(s_y)$ gives $b(s)Y_k(Us)=b(0)X_j(s)$. Since $X_j(s)$
and $b(s)$ are nonzero, this proves

$$
\frac{Y_k(Us)}{X_j(s)}=\frac{b(0)}{b(s)}.
$$
