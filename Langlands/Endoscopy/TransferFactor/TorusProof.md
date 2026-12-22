# Transfer for a torus

`Langlands.Endoscopy.TransferFactor.torusTransfer` proves
`TorusTransferStatement` by specializing Langlands–Shelstad,
*On the definition of transfer factors* (1987), §§2.5–2.6, 3.2–3.7,
especially PDF pp. 22, 24–25 and 27–28
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
The calculation uses the ordinary quasi-split convention of §3.7.

For each $w$, the quotient $s_H(w)s_0(w)^{-1}$ belongs to the fiber
over $1$ in the ambient group by the inclusion of the endoscopic
group. The two sections act in the same way on the shared dual torus.
Applying this equality to the translate of $t$ by $w^{-1}$ shows that
the quotient centralizes $j(t)$. The centralizer condition and injectivity
of $j$ give a unique $c(w)$ with
$$
s_H(w)=j(c(w))s_0(w).
$$
Multiplying these equations at $w,w'$ and moving $j(c(w'))$ past
$s_0(w)$ proves the cocycle law for $c$.

The empty root pairing has an empty set of orbit representatives.
Both sections realize the $\chi$-embeddings by taking empty auxiliary
data. Conversely, every representative set is empty, and any expression
in simple reflections has empty list of indices. Its lift, the cochain
and the gauge sign are all trivial. Thus each embedding recovers its
section. This gives a witness for `IsDeltaIIITwoValue` and shows that
every witness gives the same value $\langle c,\gamma_T\rangle$. The
interpretation as the character attached to the embedding uses the
supplied torus pairing in the direction of §3.5.

On the geometric side, commutativity after base change gives an empty
root set. Hence $\Delta_{II}=1$, and the two discriminants descend
from $1$, giving $\Delta_{IV}=1$. The identity of the commutative
ambient group kills its derived subgroup. Cancelling the maximal torus
inclusion shows that the map from the torus in the simply connected
cover vanishes. Its base change also vanishes, so the restriction of
every dual element is $1$.

Both cohomological characters therefore evaluate to $1$ on this
restriction. This proves the product formula for arbitrary such
characters. In the nonarchimedean setting the local duality theorem
`Langlands.Endoscopy.LocalDuality.torusDuality` for the torus
$T_{\mathrm{sc}}$ expresses the Tate–Nakayama value as a homomorphism
evaluated at the restricted point, which is $1$; so the concrete factors
$\Delta_I$ and $\Delta_{III_1}$ equal $1$ whenever their auxiliary data
exist. Their default branches also equal $1$, so the equalities
$\Delta_I=\Delta_{III_1}=1$ need no existence theorem for the auxiliary
data. Multiplication leaves precisely $\langle c,\gamma_T\rangle$.
