# Transport of the neutral spectral centralizer

`realEllipticSpectral` proves `RealEllipticSpectralStatement`. Write
$C=\operatorname{chart}(g)$ and $T=\operatorname{twist}(r)$. The hypothesis
`Matches s g r` says $Cs=TC$. Under this hypothesis, conjugation by $C$
carries `identityPart s` onto `neutral r`.

## Transport before taking components

`EllipticSpectral.push_commutant` proves the equality of sets of actions
`push g '' commutant s = elements r`.
For a dual group element $d$ commuting with $s$, set $t=CdC^{-1}$.
On vectors $Cv,Cw$, `pairing_chart` gives

$$
\operatorname{cross}(tCv,tCw)
 = \operatorname{pairing}(dv,dw)
 = \operatorname{pairing}(v,w)
 = \operatorname{cross}(Cv,Cw).
$$

Surjectivity of $C$ covers every pair of vectors. Also
$tTCv=Cds v=Csd v=TtCv$, and `LinearEquiv.det_conj` gives $\det(t)=\det(d)=1$.
These are precisely the three conditions defining `EllipticInvolution.centralizer r`.

Conversely, for $a$ in this centralizer the proof forms $C^{-1}aC$.
The pairing identity and determinant invariance make this a dual group element.
Applying $C$ to both sides of the desired commutation relation reduces it to
$Ta=aT$. Conjugating the resulting action by $C$ recovers $a$ pointwise.

## The identity components

`pushHomeomorph` uses `Equiv.arrowCongr` on the two spaces of all functions.
For fixed $x$, evaluating the forward map at $x$ sends $u$ to $C(u(C^{-1}x))$.
This is continuous by evaluation at $C^{-1}x$ and continuity of the
finite-dimensional linear map $C$. The inverse uses $C^{-1}$ in the same
way. `continuous_pi` gives continuity in both directions for the pointwise
topologies. The identity belongs to `commutant s` and maps to the identity.
Applying `Homeomorph.image_connectedComponentIn` and substituting the equality
of sets above proves the result.

This is the coordinate comparison used in `EllipticSpectral.image_identity`.
The spectral construction in [Kaletha, §§4.7–4.8, pp. 24–25](https://arxiv.org/abs/2210.02519v2)
uses the neutral centralizer as the dual group of the endoscopic datum.
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, p. 196, (ECR), item (3)](https://arxiv.org/abs/2410.13504v3)
describes the factorization of the parameter through the endoscopic embedding.
The proof here concerns only the indicated topological components of the
complex actions. It requires no comparison with algebraic components.
