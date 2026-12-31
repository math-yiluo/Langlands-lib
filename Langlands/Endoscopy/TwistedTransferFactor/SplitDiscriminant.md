# The fixed-space quotient at a split exchange

`SplitDiscriminantStatement` compares the fixed-space discriminant of the [split twist](SplitExchange.md) on $G\times H$ with the ordinary discriminant of the norm in $G$. The fixed Lie algebras have the same dimension $r$. The twisted moving determinant is $2^r$ times the ordinary one. For a nonarchimedean local field the corresponding multiplier on `sqrtDiscriminant` and on `Transfer.deltaIV` is $\sqrt{|2|_F^r}$.

Let $F$ have characteristic zero and let $G,H$ and their product be affine and locally of finite type over $F$. Choose an isomorphism $\tau:H\simeq G$ and write $N(p)=p_1\tau(p_2)$. For $a$ the differential of $\operatorname{Int}(p)\circ\theta$ and $b$ the differential of $\operatorname{Int}(N(p))$, take $r=\dim\ker(1-b)$. The determinant uses $1-a$ on the quotient by $\ker(1-a)$, and similarly for $b$. The [linear exchange calculation](ExchangeDeterminant.md) applies to the two differentials in the product coordinates. This part applies to all rational points.

The local comparison uses the residue-normalized absolute value and the nonnegative real square root viewed in $\mathbb C$. For the [quotient defining $\Delta_{IV}$](../Transfer/Matching.md) take regular representatives of $p$ and of $N(p)$ in the respective spaces. Keep the auxiliary extension, target twist and regular auxiliary element the same, so the two denominators agree. The ordinary twist here refers to the source $G$.

## Comparison with the ambient torus quotient

The determinant in `Transfer.deltaIV` includes the moving toral directions. KS §3.3 defines $G^{\delta\theta}$ to be the identity component of the fixed group. For a strongly twisted regular element the full centralizer $T_\delta=\operatorname{Cent}(G^{\delta\theta},G)$ of this component is a maximal torus. The first numerator in KS §4.5 divides by $\operatorname{Lie}(T_\delta)$. In the regular split case where $\ker(1-b)$ is the ordinary torus Lie algebra, the anti-diagonal directions responsible for $\sqrt{|2|_F^r}$ also lie inside $\operatorname{Lie}(T_\delta)$. Thus this extra multiplier belongs to the Library fixed-space quotient and disappears in the KS torus quotient. The sign change from $a-1$ to $1-a$ disappears under absolute value. The Lean statement computes the Library quantity only.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 and §4.5 p. 46, ambient torus and fourth factor for comparison with the fixed-space quotient.
