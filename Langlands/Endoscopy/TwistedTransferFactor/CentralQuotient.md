# The two anti-diagonal central quotients on geometric points

`CentralQuotientStatement` concerns two stable maximal tori in a group scheme over a field of characteristic zero with a common automorphism and common choice of derived cover. On geometric points, the product of the cover maps carries the anti-diagonal central subgroup of the two preimage tori into the anti-diagonal central subgroup of the two maximal tori. The product of the maps $(1-\theta)\pi$ has this property too. There is a unique `StableQuotient.Differential` between the corresponding quotients whose map on representatives is that product.

For maps $f,g$ from abelian groups to a common group $H$, `centralAnti` consists of pairs $(x,y)$ with $f(x)$ central in $H$ and $g(y)=f(x)^{-1}$. When the maps respect actions by automorphisms, `centralPair` uses this stable subgroup to form a quotient with the induced action.

`StableTorus.scPair` uses the inclusions in the simply connected cover and `StableTorus.torusPair` the two inclusions in the ambient group. These give the groups of representatives modulo the central relations defining $U$ and $S$ in the geometric construction of KS §4.4 for $H_1=H$. All centers in these definitions are centers of groups of geometric points. The differential `pairDiff` uses the restriction of the common automorphism on each maximal torus. The statement concerns groups with Galois action. It does not construct quotient group schemes or a duality pairing.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–38 for $U$, $S$ and the differential from the product of preimage tori.
