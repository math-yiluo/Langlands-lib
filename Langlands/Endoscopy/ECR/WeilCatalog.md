# Infinitesimal signs of the twisted endoscopic factors

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.6 and
the proof of Theorem 5.4.1, use conjugate self-dual characters to modify
the two factors of a splitting. The sign in §4.1 is computed by pairing
infinitesimal Weil constituents. Here the Weil group is the subgroup for
a quadratic extension of a $p$-adic field, with a chosen lift of conjugation.

`WeilPullback` takes an equivariant homomorphism from this subgroup to the
character domain of the catalog. The required continuity concerns the
pullbacks of catalog characters. If $\eta(cz)=\eta(z)^{-1}$, then the pulled
back character $\chi$ satisfies $\chi(c(w^{-1}))=\chi(w)$ by equivariance
and inversion.

`WeilCatalog` assigns a GL Arthur class of the specified dimension to each
block and requires that twisting by such a character realizes the actual
scalar twist on these classes. Equality in `SizedArthur` keeps track of the
dimension as well as equality up to conjugacy. This is input on parameter
classes. The multiset law `classes_twist` follows by taking infinitesimal
constituents and using the twist calculation. The finite image lemma for
conjugate self-dual Weil characters supplies boundedness here.

`sign` is $(-1)^r$ on the multiset obtained by concatenating the infinitesimal
multisets of all the blocks. In `sign_factor`, the defining multiset equality
of an endoscopic factor makes its entire multiset the image under one twist
equivalence. This equivalence commutes with conjugate duality and preserves
$r$. The argument concerns the pair sign and does not identify it with an
Aubert scalar of a representation.
