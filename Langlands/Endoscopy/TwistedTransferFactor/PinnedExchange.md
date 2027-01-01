# The signed split twist in the classification coordinates

`PinnedExchangeStatement` identifies the action on the product of two general linear group schemes with `splitGLTwist` on matrices. The first projection of the exchange norm is onto and detects rational twisted conjugacy. The source satisfies `Classification.PrincipalCuts.InvolutiveGroup`, and over a nonarchimedean local field the action has finite geometric outer order.

## Coordinates

Use the split algebra $F\times F$ with the left projection distinguished, as on pp. 5–6 of Mok. Conjugation exchanges the factors. Let $\Phi_n$ be the antidiagonal matrix with entries $1,-1,1,\ldots$ from top to bottom. Write

$$
 \tau(g)=\Phi_n\,{}^t(g^{-1})\,\Phi_n^{-1}.
$$

For the split restricted group take $\mathrm{GL}_n\times\mathrm{GL}_n$ over $F$. The isomorphism used in [Exchange.twist](SplitExchange.md) is [PrincipalCuts.SplitGL.pinned](../Classification/AubertPinned.md). This is the scheme automorphism that realizes $\tau$ in the classification coordinates. In the original ordered matrix coordinates the exchange acts as $(a,b)\mapsto(\tau(b),\tau(a))$, the signed involution of [SplitTwist](../SplitTwist.md). The choice of $\Phi_n$ concerns the twist of the restricted group. Mok also uses an unsigned matrix to define the unitary group.

## Reduction to ordinary conjugacy

Changing the second coordinate by $\tau$ gives `cycle`, in which the action is just interchange. Multiplying the two entries in this order gives

$$
  D(a,b)=a\tau(b).
$$

Thus $D$ is the left component of the product of a point and its twist. Every matrix occurs, and two points are rationally twisted conjugate exactly when their $D$ values are conjugate in $\mathrm{GL}_n(F)$. These assertions concern the exchange norm on all points. They do not identify a particular endoscopic norm chart or compare orbital measures.

The algebraic assertions are stated over any field, and the formulas also handle the empty matrix. In [AubertSource](../Classification/AubertSource.md), `InvolutiveGroup` requires connected reductivity and involutivity on rational points. Over the indicated local fields its `outer` theorem gives the geometric condition by density of rational points.

## Sources

- `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, arXiv v5 pp. 5–6, choice of the left projection and formulas (1.0.1)–(1.0.2) for the signed twist.
