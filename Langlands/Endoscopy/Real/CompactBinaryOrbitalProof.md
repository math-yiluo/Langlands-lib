# The scalar for compact binary transfer to a point

`Langlands.Endoscopy.Real.compactBinaryOrbital` proves
[`CompactBinaryOrbitalStatement`](CompactBinaryOrbitalStatement.md).
For the compact binary group $G$ and reflection $\theta$, let $Z_t$ be the
stabilizer of $t$ under twisted conjugation. The scalar that makes both
outer packet sums agree with evaluation on the point is exactly the total
mass of $Z_t$.

## The chart and the outer component

For $d<0$ and the chosen complex square root of $d$, the proof takes the
rotation chart $e$ from [`compactBinaryPacket`](CompactBinaryPacketProof.md)
at universe zero. The radius $r=\sqrt{-d}$ satisfies $r^2=-d$ by `Real.sq_sqrt`.
For each stable section $\phi$, the packet theorem gives a surjective
projection $p$ from the full parameter centralizer and a proof of
`HasComparison` for $p$. Write $q$ for `CompactBinary.determinant`, the
isomorphism from the component quotient to $\mathbb Z/2$. Lift $q^{-1}(1)$
along $p$. By `projection_det` this lift has sign $-1$. Conversely, for
**any** $s$ of sign $-1$, injectivity of `binarySigns` gives $q(p(s))=1$
in additive notation, as required to evaluate the two sums.

## Recovering the scalar

Fix $t\in G$, Haar measure $\mu$ on the circle, two-sided Haar measure
$\eta$ on $Z_t$ and a quotient measure $\nu$ compatible with $e_*\mu$ and
$\eta$. For a continuous complex test $f$ write

$$
 O_t(f)=\int_{Z_t\backslash G} f(x^{-1}t\theta(x))\,d\nu(x),\qquad
 I_t(f)=\int_{S^1} f(e(z)t\theta(e(z))^{-1})\,d\mu(z).
$$

`HasComparison` characterizes each of the refined and arbitrary-extension
sums at a proposed value $v$ by the equality $v=I_t(f)$. The lemma
`IsRotation.factor_iff` identifies $c=\eta(Z_t)$ with the condition
$cO_t(f)=I_t(f)$ for all such $f$. It uses the Weil integral formula on the
left quotient and tests necessity on the constant function one, whose
circle integral is nonzero.

Suppose `PointIdentity` holds. For each $f$, choose the constant function
$F$ on `Unit` with value $cO_t(f)$. This satisfies `PointTransfer` by
definition. The refined sum at that value gives $cO_t(f)=I_t(f)$, proving
necessity. In the other direction, every transferred $F$ satisfies
$F(())=cO_t(f)=I_t(f)$. Applying both characterizations at $F(())$ gives
the two sums required by `PointIdentity`.

## Probability measure

`IsRotation.quotient_exists` supplies a probability Haar measure on $Z_t$
that is right invariant and admits a compatible quotient measure.
`IsRotation.half` gives mass $1/2$ to each stabilizer element. For any such
probability normalization, `IsRotation.quotient_integral` gives integrability
of the orbit function on the quotient. The constant function with value
$1\cdot O_t(f)$ is a transfer at scalar one. It is unique because the
transfer equation fixes its value at the only element of `Unit`.

## Relation to the character identity

The outer sums follow Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1,
pp. 195–197, especially (ECR) on p. 196 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The matching equation uses the single-orbit form of Kaletha, §7.2, (7.2.1),
p. 51 (`kaletha-disconnected-2210-02519-v2`, SHA-256
`8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`),
with inversion of the conjugating variable to pass to the left quotient.
For the role of centralizer measures see Kaletha–Mezo, p. 48 before
Lemma 6.5.3 and pp. 51–52 in the proof of Lemma 6.6.1
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The criterion for a variable scalar and continuous tests is a deduction in
this binary model. It leaves the identification of an absolute transfer
factor separate.
