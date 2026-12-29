# A nonzero ordered match for the symplectic plane

`Langlands.Endoscopy.Classification.OrderedUnitMatchStatement` asks for
a single tensor satisfying the normalized geometric transfer equation.
The motivating use of a tensor is (ECR2) in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §1.6, p. 22. See also §§1.1–1.2,
pp. 16–17, and §§1.5–1.6, pp. 19–23 for the group and endoscopy
conventions. The example is a consequence of the explicit rank-one
transfer formula and its image theorem.

For a p-adic field $F$, take the symplectic plane, whose group is
$G=\mathrm{SL}_2(F)$ by $g^{\mathsf T}Jg=(\det g)J$ for the standard
alternating matrix $J$. The positive factor is the point $\mathrm{Sp}_0$
(dual standard dimension one). The negative factor on the connected
side is the norm-one torus $T$ of $E=F(\eta)$ with $\eta^2=d$ nonsquare.
This is the special orthogonal group of the anisotropic norm plane.
Indeed multiplication by a unit of norm one preserves the form and has
determinant one. After dividing by the image of $1$, a special isometry
fixes $1$ and acts trivially on its orthogonal line by the determinant
condition. We use the point first and $T$ second.

Fix a nontrivial unitary additive character $\psi$, a pinning parameter
$t\in F^\times$, and Haar measures $\mu,dt$ on $G,T$. The statement
selects a nonnorm $c$ and compatible quotient measures for the two
representatives `embed d z` and `scaled z c` at every regular $z$.
Its relation $R(\varphi,b)$ uses `EllipticSL2.Transfers`. At
$z=a+b_0\eta\in T$, $b_0\ne0$, the [difference formula](../EllipticSL2/Transfer.md)
reads
$$
 b((),z)=\kappa(t)\lambda(E/F,\psi)\kappa(b_0)
 \sqrt{|4db_0^2|}\,(O_0(\varphi)-O_1(\varphi)).
$$
Here $\kappa$ is the norm sign, the absolute value is residue-normalized
and `padicLambda` uses the [self-dual additive measure](../EllipticSL2/PadicTransfer.md).
For $t=1$ this is Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Example 3.37, pp. 74–75 (PDF pp. 87–88), with the
standard pinning and the swap matrix in $\mathrm{PGL}_2$ for the
nontrivial Galois element of $E/F$. The coefficient $\kappa(2b_0)$
of (2.5.1), pp. 58–59 (PDF pp. 71–72), corresponds to $t=2$.

For instance one can take $F=\mathbf Q_3$ (`PadicField.rational 3`),
$d$ a uniformizer and $t=1$. Nonsquareness follows from
[`Rigid.SL2.uniformizer_not_isSquare`](../Rigid/SL2RigidExistence.md),
and [`HarmonicAnalysis.nonempty_unitaryAdditiveCharacter`](../../HarmonicAnalysis/AdditiveCharacterExists.md)
supplies the choice of $\psi$. With Borel measurable spaces one can take
`Measure.haar` on $G$ and [`torusProbability`](../EllipticSL2/Haar.md)
on $T$. The statement keeps these inputs general.

The required tests are a nonzero Schwartz–Bruhat function $\varphi$
on $G$ and the two constant functions one on the point and on $T$.
Their ordered tensor matches $\varphi$, and the orbital difference is
nonzero at some regular element. Thus even on pure tensors $R$ cannot
imply the empty relation. No decomposability claim is made for transfers
of arbitrary tests.

There is also a conditional application to [packet tables](LocalPackets.md).
Fix any table, transfer assignment and symplectic key with component
element $s$. Assume a one-point positive group and topological group
isomorphisms $\alpha$ from $G$ to the table group and $\beta$ from $T$
to the negative identity subgroup. Then $M(f,h)$ applies $R$ to
$f\circ\alpha$ and the tensor evaluated at $(1,\beta(z))$. A supported
table test and two connected tests realize the very same functions in
these coordinates. If `E.Matches` is empty, the implication from $M$ to
`E.Matches` fails even with the support restriction.

This last assertion tests a proposed comparison on actual test spaces.
It does not construct a table, identify its measures with $\mu,dt$, or
prove that the twists and induced embedding of an arbitrary table datum
give the displayed equation. Those identifications are needed to use
the equation as the source match for that datum, in view of Remark 1.6.1
of Atobe et al.
