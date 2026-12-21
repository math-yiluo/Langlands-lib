# Ordinary transfer on a torus

`Langlands.Endoscopy.TransferFactor.TorusTransferStatement` specializes
Langlands–Shelstad, *On the definition of transfer factors* (1987), §§2.5–2.6
and §§3.2–3.7, to $G$ a torus. We use the ordinary quasi-split product $\Delta_0$
of §3.7 and the direction $\xi\xi_{T_H}=c\xi_T$ in §3.5. In particular the
character is evaluated on $c$, with no inversion. This determines the
normalization that takes value one at the identity.

## Data

For a torus $G/F$ take a maximal torus $T$ with a simply connected derived
cover as in `AlgebraicFundamentalGroup.Choice`. Identify the endoscopic torus
with $T$ and use the identity on it. We use the actual characters and
cocharacters after base change to a separable closure $K$. The pairing
`TorusCase.pairing` is their integral perfect pairing with the empty root
and coroot families. `TorusCase.base` and `TorusCase.rootHom` use the empty
set of simple roots and the empty family of root homomorphisms.

Write $W$ for a group mapping to $\operatorname{Aut}(K/F)$. In the matrix
model of an endoscopic datum the embedding is inclusion. Assume the two
dual splittings have the same inclusion $j$ of $\widehat T$ and that their
sections $s_0,s_H$ act on it by the geometric action through $W$. Here the
sections denote their matrix coordinates. The statement gives the unique
function $c$ determined by
$$s_H(w)=j(c(w))s_0(w)$$
and asserts the cocycle law for the dual action. Uniqueness refers to these
fixed sections. The Weil group and the torus correspondence enter as inputs.
`IsTorusPairing` imposes multiplicativity on cocycles and triviality on
coboundaries, which do not characterize the Langlands correspondence. In the
local application take $W=W_F$ and the classical Langlands pairing.

## Factors

The statement asserts that the geometric root set is empty and that the
restriction of every dual point to $X_*(T_{\mathrm{sc}})$ is trivial.
For every point $\gamma\in T(F)$, arbitrary data on the empty root sets
and any absolute value it gives
$$\Delta_{II}=\Delta_{IV}=1,\qquad
  \Delta_{III_2}=\langle c,\gamma\rangle.$$
The last equality includes both a witness for `IsDeltaIIITwoValue` and the
computed value of `deltaIIITwo`. The absence of roots removes the two
$\chi$-cochains and the Tits representatives from the comparison of the
sections in §3.5.

`TorusCase.PairingProduct` expresses the five-term formula over any such
field. Take any two characters $e_I,e_{III}$ of the Galois-fixed dual of
$T_{\mathrm{sc}}$, as obtained by pairing the splitting and conjugacy
classes respectively and pulling back from components. For the restricted
point $\kappa$ the assertion is
$$e_I(\kappa)\,\Delta_{II}\,e_{III}(\kappa)^{-1}\,\Delta_{III_2}\,\Delta_{IV}
  =\langle c,\gamma\rangle.$$
Only the value of these characters at one is needed. In the nonarchimedean
setting of `deltaI` and `deltaIIIOne` the statement also gives both of those
functions equal to one and their actual product with the three other
factors equal to the same character. These are total functions, with value
one also when their auxiliary data have no witness. This last assertion
does not construct a rational splitting or assert existence of the
splitting invariant for arbitrary inputs.
