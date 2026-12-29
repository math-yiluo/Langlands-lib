# The geometric representative with a z-pair

`AuxiliaryCycleStatement` takes two geometric lifts for the same inner section and two auxiliary tori for a common z-extension, over a field of characteristic zero. Suppose the given rational elements of the extension project to the norms of the two torus coordinates. Then there is a unique prescribed representative and a unique differential with the specified map on representatives. This pair is a cycle and forgetting its auxiliary coordinates recovers the original geometric representative. Changing the lifts with fixed underlying twisted elements and fixed rational auxiliary elements changes the cycle by a total boundary.

For cochains $v,w$ in the two preimage tori and points $x=(t,p)$, $y=(s,q)$ in the pullbacks, `AuxiliaryTorus.Represents` uses the images of $(v^{-1},w)$ and $(x,y^{-1})$. The cochains must map to those defined by the conjugators, $t,s$ are the two torus coordinates, and the auxiliary coordinates are the geometric points of the rational arguments $p,q$. The comparison of cycles under changes uses the same two tori and the same norm maps throughout.

This is the geometric side of the z-pair construction in KS §4.4 on the explicit quotients of `AuxiliaryQuotient`. The hypotheses concern given norm morphisms and lifts. The cycle and boundary assertions do not require the short exact sequence criterion, a choice of the dual embedding or a pairing.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 38–39 for the geometric cochains and pp. 42–43 for the two pullback coordinates and hypercocycle equation.
