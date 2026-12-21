# The adelic invariant of a pair of tori

The reference is Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§3.4 and §6.3, in particular (6.3.1) and the construction leading to (6.3.2).
All definitions here belong to `Langlands.Endoscopy.TransferFactor.Global`.

As in `GlobalInvariant` let $K=\overline F$ and $B=K\otimes_F\mathbb A_F$.
An $F$-morphism $f:T\to U$ acts on algebra-valued points by `torusMap`.
`mapAdeleQuotient` descends this map to the quotient of $T(B)$ by $T(K)$.
Evaluation commutes with scalar extension by associativity of composition.
This gives both descent and the Galois equivariance proved in
`mapAdeleQuotient_smul`. Thus `mapAdeleH1` is the induced homomorphism $f_*$
on continuous degree-one cohomology with discrete coefficients. `PullsBack`
expresses the contravariant map on fixed dual points by evaluation on every
geometric cocharacter after composition with $f_K$.

`RelativeTorus` supplies a torus $U$ presented by maps $l:T_{sc}\to U$ and
$r:\bar T_{sc}\to U$ as in `TransferFactor.IsInvariantQuotient`. The preimage
tori use the same simply connected cover. For the ordered pair with the
reference element second, `RelativeTorus.mu` computes
$$\mu=l_*(\mu_T^{-1})\,r_*(\mu_{\bar T})
\quad\text{in } H^1(\operatorname{Gal}(K/F),U(B)/U(K)).$$
This is the geometric formulation. On representatives it applies the quotient
map of §3.4 to $(v(\sigma)^{-1},\bar v(\sigma))$ and then divides out by
$U(K)$. The order of projection and application of the quotient map commutes
since both maps are defined over $F$.

`RelativeTorus.HasMu` takes the two single-torus classes from `HasMuT` and
`RelativeTorus.HasValue` pairs their image with a supplied fixed element of
$\widehat U$ using `Stabilization.Elliptic.HasAdelicTorusValue`. This uses the
arithmetic fundamental classes and the component of the supplied point.
For LS one supplies $s_U$ of §3.4, which pulls back to both prescribed
restrictions of the endoscopic element. The predicates work for arbitrary
fixed points and do not construct a simultaneous lift. The product over
places and the ratio of the two pairings are separate identities.
