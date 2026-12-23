# Comparing roots on the preimage torus

`Langlands.Endoscopy.TransferFactor.ScRootPullbackStatement` concerns a connected
reductive group $G$ over a field $F$ with separable closure $K$. Fix a choice
`a` of maximal torus $T$ and simply connected derived cover $G_{\rm sc}$, with
affineness instances for both groups. Let $T_{\rm sc}$ be the preimage torus and
$f$ the base change to $K$ of `a.scToTorus` from $T_{\rm sc}$ to $T$.

Suppose $P,Q$ are any finite-indexed root data satisfying `IsRootDatumOf` for the
respective inclusions of $T_K$ in $G_K$ and $(T_{\rm sc})_K$ in $(G_{\rm sc})_K$.
The assertion is the existence of a bijection $e$ of their index types such that
for each index $i$ of $P$,

$$
 f^*\alpha_i=\beta_{e(i)},\qquad f_*\beta_{e(i)}^\vee=\alpha_i^\vee.
$$

Here $\alpha$ and $\beta$ denote roots of $P$ and $Q$, respectively. The map on
cocharacters is `a.corootMap K`. No identification of the whole lattices is asserted.

## Origin

Langlands and Shelstad, *On the definition of transfer factors* (1987), §3.2,
PDF pp. 21–22 (`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`), use the
roots of $T$ when computing the splitting invariant for $T_{\rm sc}$. The statement
makes the root identification explicit for the map used in `IsDeltaIValue` and
includes its compatibility with the coroots entering the torus products of §2.3.
It extends the comparison to arbitrary characteristic. Its mathematical basis is
that restriction to the derived group preserves the root and coroot correspondence,
and a central isogeny of semisimple groups pulls back roots and pushes forward
coroots. The split pinned version is expressed by `SplitPinning.DerivedCoverPinning`.
Here the data are on the actual base changes and can use arbitrary indexings.
This module states the comparison.
