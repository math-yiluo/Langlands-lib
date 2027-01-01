# The transfer character of a real or complex torus

`Langlands.Endoscopy.TransferFactor.Arch.torusTransfer` proves
[`Arch.TorusTransferStatement`](ArchTorus.md). For the two fixed Weil
sections, the ordinary quasi-split product and its ratio satisfy
$$
  \Delta_0(t)=\langle c,t\rangle,\qquad
  \frac{\Delta_0(t)}{\Delta_0(t')}=\langle c,t/t'\rangle.
$$
Here the pairing is any supplied `IsTorusPairing`. The order of the
sections and the five terms follow Langlands and Shelstad, *On the
definition of transfer factors* (1987), §§3.2–3.7, PDF pp. 22, 24–25,
27–28 (`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

The [general torus computation](TorusProof.md) gives the unique cocycle
$c$ satisfying $s_H(w)=j(c(w))s_0(w)$. With no roots, the two
$\chi$-embeddings reduce to the sections, so §3.5 gives
$\Delta_{III_2}(t)=\langle c,t\rangle$. The empty root product gives
$\Delta_{II}=1$, and both discriminants are one. Raising their ratio of
square roots to `Arch.placePower F` therefore gives $\Delta_{IV}=1$
at either place.

The same computation gives `scRestriction F K a sT = 1`. Each
[`HasSignValue`](ArchFactors.md) witness evaluates this restricted dual
character on a norm-zero cocharacter, so the value is one. For
$\Delta_I$ this is the factor itself. For $\Delta_{III_1}$ it is the
inverse of the factor, which again forces the factor to equal one.
When a witness is absent the respective selector returns one by
definition. These identities require no existence assertion for the
splitting invariant.

Substituting all five values leaves the character `pair c`. Applying
`map_div` to this homomorphism on rational points and coercing the
quotient of complex units to $\mathbb C$ gives the ratio formula.
