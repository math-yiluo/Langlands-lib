# Adelic conjugation and the two kernels

This is the geometric reduction in the proof of Kottwitz, *Stable trace
formula: elliptic singular terms* (1986), Theorem 6.6, p. 383, at
(6.6.2) and (6.6.3). Fix a transporter $g$ taking $\gamma$ to the reference
point, a compatible chart $c$ and a representative $z$ of the resulting
class. In these coordinates a twisted cocycle $b$ has values in the derived
centralizer of $\gamma$ via

$$a_\sigma=g^{-1}c.i(b_\sigma)g.$$

The set `kernelIntersection` imposes the two conditions at the cocycle
level. The image of $a$ in the full centralizer is the coboundary of an
element centralizing $\gamma$ over the geometric adeles. In the simply
connected group $D$ the cocycle $a$ itself is a coboundary. The map
`E.twisted z` is the evaluation in (2.3.1).

Assume the duality laws in `DerivedObstruction`. For these fixed coordinates,
the image of the intersection consists of exactly the difference invariants
obtained by replacing $\gamma$ with one of its $G(\mathbb A_F)$-conjugates.
Consequently the orbit meets $G(F)$ if and only if the inverse of the
first obstruction belongs to this image. Identifying the image arithmetically
with the kernel of (6.5.1) is a further step.
