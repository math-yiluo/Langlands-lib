# The ordinary torus term in the real elliptic compound pairing

`Langlands.Endoscopy.TransferFactor.RealCompoundComparisonStatement` compares
the $\Delta_{III_2}$ of Langlands–Shelstad §3.5 with the two character
contributions to `EllipticCompound.deltaIII`. For a compatible lift $x$
with sign coordinate $z$, the comparison is
$$
\Delta_{III}^{\rm compound}(x)\,\Delta_{III_2}^{\rm LS}(\gamma)
  = \operatorname{signLabel}(z,r).
$$
The sign is evaluated on the parameter sign $r$. For a signed Weyl lift
with a rotation from chart $s$ to chart $t$, it is evaluated at
$z=w^*t/s$. The statement includes uniqueness of $z$ with the prescribed
class and uniqueness of the ordinary value among `IsDeltaIIITwoValue`
witnesses. It assumes the existence of a witness, excluding the default
branch of `deltaIIITwo`.

## Parameters and lifts

The data include a matrix endoscopic datum $D$ over the real Weil group
and a [`VaryingSections.QuasiSplitChoice`](VaryingSections.md) $C$ with
maximal torus $T$ over $\mathbb R$. `RealCompound.ordinary` evaluates
`deltaIIITwo` on the image $\gamma$ of the chosen point. The sections
$s_0,s_H$ used in `Matches`, `HasValue` and `ordinary` are separate
arguments; they need not equal `C.section₀` and `C.sectionH`.
The Weil projection is `RealWeil.toGalois`. The group $Y$ of lifts is identified
by `liftIso` with the abelianization of $T(\mathbb R)$ used for the
torus pairing. The second coordinate of $x$ maps to $\gamma$.
The projection $\pi$ of $Y$ to the $m$ ordinary circles is the one used
in `EllipticCompound.compatible`.

`IsAngularPairing` specifies the input from the Langlands correspondence
for tori. The dual map $J$ is equivariant, and on the angular cocycle
of weight $k$ in coordinate $i$ the pairing is $\pi(y)_i^k$. This
normalization is imposed separately for each norm-one circle. The
connected lift character $\tau$ is supplied by the same pairing on a
dual cocycle $\phi_H$. The parameter $\phi_G$ is the image under $J$
of the torus component of `ellipticSection b`, with $b$ zero on the
last plane. The duality of the compound group is given in its normalized
form, with the restriction property of `RealEllipticCompoundStatement`.

`Matches` asks that for each pair of $\chi$-embeddings with matrix parts
$c_G,c_H$, the same ambient parameter factors through them using
$\phi_G,\phi_H$, allowing a dual torus coboundary on $\phi_H$.
This is a condition on the parameters before evaluation. The relation
$c_H=j(c)c_G$ of §3.5 then makes $c$ represent $\phi_G/\phi_H$.
In particular the LS torus term contributes the angular character
divided by $\tau$. Kaletha–Mezo use the **inverse** parameter on the
twisted part and $\tau$ on the connected part, so the two character
contributions cancel against that LS term.

This is the comparison on matching parameter data. The sign comes
from the twisted geometric class. The formula makes no identification
of that class with an ordinary $\Delta_{III_1}$ invariant. It neither
constructs the torus correspondence nor requires the nonarchimedean
local duality hypotheses of the ordinary five-factor product.

## Sources

* Langlands–Shelstad, *On the definition of transfer factors* (1987),
  §§2.6 and 3.5, especially PDF pp. 27–28,
  `langlands-shelstad-1987-definition-transfer-factors`, SHA-256
  `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.
* Kaletha–Mezo, §6.10, Lemma 6.10.6 and its proof, pp. 79–80,
  `kaletha-mezo-2605-06922-v1-pdf`, SHA-256
  `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.
