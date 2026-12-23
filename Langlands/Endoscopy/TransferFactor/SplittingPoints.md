# Cocharacter evaluation and transport for the splitting cocycle

In `Langlands.Endoscopy.TransferFactor.Splitting`, let $K/F$ be an extension of
fields. For a commutative group scheme $T$ over $F$ and a cocharacter $\nu$ of
$T_K$, `eval T ν c` evaluates $\nu$ on the unit $c\in K^\times$ using the identity
test object over $K$. It then uses `basePoints` to view the result in $T(K)$.
The lemma `eval_eq` identifies this operation with `WeilGm.cocharacterValue` by
comparing the two test objects for the multiplicative group. The lemma `smul_eval`
proves $\sigma(\nu(c))=(\sigma\nu)(\sigma c)$ for $\sigma\in\operatorname{Aut}(K/F)$
by projecting the maps of schemes and using `TorusPointsTensorGalois.transportEvaluation_left`.

For an affine group scheme $G$ with `GaloisPinningData` over $K/F$, `embed` is
the inclusion of points of the pinned torus $\bar T_K$ in $G(K)$. Suppose $K$ is
infinite, $G$ is locally of finite type, $i:T\to G$ is a maximal torus, and
$e,e':\bar T_K\simeq T_K$ satisfy `IsConjugatingIso` for $h,h'\in G(K)$.
Write $\beta_e(j)=\alpha_j\circ e^{-1}$ for `transportedRoot d e j`.
If $h^{-1}\sigma(h')=gt$ with $g$ a normalizer point acting on characters by the
Weyl element $w$ and $t$ a pinned torus point, `root_transport` proves

$$
 \sigma\beta_{e'}(j)=\beta_e(w(\sigma j)).
$$

The action on the index on the right is the pinned torus's ordinary Galois
root action `d.galoisAction`. No base stability is needed for this equality.

The proof first checks equality of cocharacters after conjugation by testing
all their values on field units. The torus factor $t$ commutes with these values,
so the normalizing automorphism of $g$ describes the change. Such tests detect
cocharacters on the split torus because the character pairing is perfect and
distinct integral powers give distinct functions on the units of an infinite
field. Transport by $e$ gives the same test on $T_K$. Finally, invariance of the
lattice pairing under simultaneous Galois transport gives `character_transport`.
Applying it to $\beta_{e'}(j)$ proves the displayed root identity.

## Origin

This is the pointwise calculation behind the action on roots used in Langlands
and Shelstad, *On the definition of transfer factors* (1987), §2.3, PDF pp. 11–13
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`). Taking
$h'=h$ relates the positivity test in the splitting cocycle to the Weyl action.
Taking $\sigma=1$ compares the indices attached to two conjugating points.
