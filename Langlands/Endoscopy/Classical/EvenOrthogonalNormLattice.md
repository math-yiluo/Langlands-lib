# The norm-integral lattice of the anisotropic binary plane

Write $O$ for the valuation ring of a nonarchimedean local field $F$.
For $d\in F$ let $Q(x,y)=x^2-dy^2$. The set `EvenOrthogonal.normPlane d`
consists of the vectors with $Q(x,y)\in O$. When $d$ has no square root in
$F$, `EvenOrthogonal.normLattice d hd` gives this set the structure of an
$O$-submodule of $F^2$. It is compact and open. The polar form
$2(xu-dyv)$ takes integral values on pairs of its vectors, including in
residue characteristic two. No assumption that $d$ is a unit of $O$ is
needed.

## Proof

Openness follows from continuity of $Q$ and openness of $O$. Equip $F^2$
with the maximum norm for the local field norm of `LocalGalois.localNormedField`.
On the compact unit sphere, $|Q|$ has a strictly positive minimum $c$ since
a nonzero zero of $Q$ would yield a square root of $d$. Divide any nonzero
vector by a coordinate of largest absolute value. Homogeneity now gives
$c\|z\|^2\leq |Q(z)|$, also valid for zero. Thus `normPlane.isCompact`
realizes the plane's norm-integral set as a closed subset of a compact ball.

For `normPlane.trace_mem`, maximize $|2u|$ on this set, say at $(u,v)$.
The pair $(u^2+dv^2,2uv)$ has norm form $Q(u,v)^2$, so
$|2(u^2+dv^2)|\leq |2u|$. The identity

$$
(2u)^2 = 2(u^2+dv^2)+2Q(u,v)
$$

and the ultrametric inequality give $|2u|^2\leq\max(|2u|,1)$.
Hence $2x\in O$ for every $(x,y)$ in the set. Apply this to
$(xu-dyv,xv-yu)$, whose norm form is $Q(x,y)Q(u,v)$, to obtain
`normPlane.pairing_mem`. The addition formula for $Q$ then gives closure
under sums. Homogeneity gives scalar closure, and negation and the sign
change $(x,y)\mapsto(x,-y)$ preserve $Q$.

## Origin

The construction and compactness argument are internal. The motivating
coordinates are the middle plane in `EvenOrthogonal.MatrixModel.gramCoeff`, with
coefficients $2$ and $-2d$. See Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §§1.1–1.2, pp. 16–17 and A.3, pp. 140–142,
for the groups and splittings. The lattice here addresses the anisotropic
plane alone. The group factorization also needs a compatible stabilizer
and a reduction of isotropic flags.
