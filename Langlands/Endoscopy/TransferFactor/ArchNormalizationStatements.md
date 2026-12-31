# Normalization identities at infinite places

These five propositions concern the ordinary transfer factors of a
quasi-split group with the endoscopic extension presented as an L-group.
They use [ArchFactors](ArchFactors.md) and the two corrected
[Whittaker products](ArchWhittaker.md). The conventions are those of
Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer* (2012), §§5.1 and 5.5, specialized to standard
endoscopy.

## Comparisons before multiplying by the epsilon factor

In `Arch.Weil` take a field isomorphic to $\mathbb R$ or $\mathbb C$,
a separable closure, and `TransferFactor.Weil.IsQuasiSplitTransferData`
for the datum $D$. Fix a pair $(h,g)$ with $g$ strongly regular and an
admissible choice $c$ for $D$. Write all five terms without arguments
when evaluated at $c$. In the formulas with $\Delta_{IV}$ use a common
absolute value $v$. The intended $v$ is the usual modulus, with the
complex local degree included in `choiceDeltaIV`.

* `DeltaIIITwoDComparisonStatement` assumes `c.invChi` admissible too.
  With $\Delta_{III_2,D}$ evaluated by inverse pairing at the inverse
  $\chi$-data as in (5.1.1)–(5.1.2), it states
  $$(\Delta_{II}\Delta_{III_2,D})(\Delta_{II}\Delta_{III_2})=1.$$
  The source of this cancellation is the change of $\chi$-data in
  Langlands and Shelstad (1987), Lemmas 3.3.D and 3.5.A. Inverting the
  characters inverts the root product.
* `DeltaZeroInverseDatumStatement` takes the inverse datum
  $D'=(H,s^{-1},\xi)$ and an admissible choice $c'$ for it at the same
  pair. It states
  $$\Delta_0(D',c')=\Delta_I^{-1}\Delta_{II}\Delta_{III_1}^{-1}
       \Delta_{III_2}\Delta_{IV}.$$
  The two inversions come from pairing with the inverse endoscopic
  element in LS §§3.2 and 3.4. This is the interpretation of
  $\Delta'_0$ in KS §5.5, p. 16.
* `DeltaZeroDPrimeProductStatement` combines the hypotheses and gives
  $$\Delta_{D,0}(D,c)\Delta_0(D',c')=\Delta_{IV}^2.$$
  Multiplication cancels the two sign pairings, and the first identity
  cancels the remaining character terms.

## The common Whittaker scalar

In `Arch.Whittaker` the real or complex coordinates are supplied by
`AdditiveData`. For the virtual representation $V=V_G-V_H$ of KS,
*Foundations of twisted endoscopy* (1999), §5.3, p. 65, write
$\delta=\det V(\operatorname{rec}(-1))$.
`EpsilonSignStatement` states $\epsilon_L(V,\psi)^2=\delta$ and
$\delta\in\{1,-1\}$. Over the reals each sign summand contributes
$(i\,\operatorname{sgn}a)^2=-1$, the determinant of the involution
on that summand. Over the complex numbers both sides are one.

`NormalizedProductStatement` uses functions satisfying
`IsWhittakerNormalizedD` and `IsWhittakerNormalizedPrime`, with the
same additive data and the same hypotheses on the pair and the three
choices as in the product above. Its conclusion is
$$\Delta_D^\lambda(h,g)\Delta'_\lambda(h,g)=\delta\,\Delta_{IV}^2.$$
Both factors acquire the same scalar in (5.5.1)–(5.5.2), which explains
the determinant on the right. These are conditional identities. They
assert neither existence of the choices nor comparison with twisted
transfer factors.
