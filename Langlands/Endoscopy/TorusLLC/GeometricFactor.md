# The section formula on geometric points

In the [finite splitting setting](FiniteMatch.md) put $\Omega=\bar F$.
Given an abstract character $\varphi:T(\Omega)\to\mathbb C^\times$,
`geometricFactor` applies the finite construction to its restriction to
$T(K)$. Write $\tilde r$ for $r$ followed by inclusion into $\Omega^\times$,
as in `geometricUnits`. Then `geometricFactor_apply` gives the value on
any geometric cocharacter $\nu$,
$$
 Z_\varphi(w)(\nu)=\prod_{g\in\operatorname{Gal}(K/F)}
 \varphi\big((p(s(g))\nu)(\tilde r(s(g)w s(gq(w))^{-1}))\big).
$$
Indeed, write $\nu$ as the extension of a cocharacter over $K$.
[Equivariance of extension](../../GroupScheme/Torus/CocharacterFieldTransport.md)
shows that $p(s(g))$ acts on it by extending the action of $g$, and
[evaluation at units](../Weighted/ScalarCocharacterPoints.md) commutes with
extension. In particular the action of $p(w)$ on the lattice depends only
on $q(w)$.

For a matched pair $(z,\chi)$ on an affine torus, `Matches.geometric_iff`
says that $\varphi$ extends $\chi$ precisely when $Z_\varphi$ is conjugate
to $z$. This follows from transitivity of extension on points.

Given $f:T\to U$, `unitPoint_map` proves compatibility of cocharacter
evaluation with $f$ by naturality of base change on points. Applying this
in each factor and using Galois equivariance of $f_*$ proves
`geometricFactor_map`. For two affine tori split by the same field and
matching with the same section and coefficient homomorphism, `Matches.natural`
therefore identifies the character paired to a pulled-back cocycle with
the pullback of the original character. The proof extends the latter
character algebraically to $U(\Omega)$ and pulls back both the extension
and the conjugating element.
