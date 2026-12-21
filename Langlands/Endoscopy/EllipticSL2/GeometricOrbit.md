# A geometric orbit of elliptic matrices

`Langlands.Endoscopy.EllipticSL2.Geometric` realizes the elliptic trace
fibre of T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on
SL₂*, §2.2, pp. 52–54 and Example 3.4, p. 61, in the action framework of
[StableOrbit](../StableOrbit.md). Use an algebraically closed Galois extension
$K/F$ in characteristic zero and write $\Gamma=\operatorname{Gal}(K/F)$.

`Point K` is a copy of $\mathrm{SL}_2(K)$ with conjugation as the left
action. Galois acts on both the group and the space entry by entry. The
instance for the group is scoped to `Geometric`. Each entry has open
stabilizer in the Krull topology since it is integral over $F$. Taking
finitely many such conditions proves `action_lc`. The homomorphism
`extend` sends $\mathrm{SL}_2(F)$ to fixed matrices and is injective on
entries. Conversely, the Galois fixed field theorem descends each entry
of a fixed matrix and injectivity descends the determinant condition.
This gives `fixedEquiv`.

Take a regular norm-one element $z=a+b\eta$ with $b\ne 0$ and $\eta^2=d$
nonsquare. The base point is $M_d(z)$ after scalar extension. By
[conjugacy](ConjugacyProof.md), a rational matrix has the trace of $M_d(z)$
if and only if its scalar extension is conjugate to the base point.
Together with descent this proves `pointEquiv`, identifying the trace
fibre with the fixed part of the orbit. Two such matrices are conjugate
over $F$ exactly when the corresponding points lie in the same orbit of
the fixed group. Indeed one extends the inverse conjugator in one direction
and descends it in the other, accounting for the order of the two points
in `MulAction.orbitRel`. The induced equivalence on quotients is
`classesEquiv`.

Given `LocalClasses d` and a nonnorm $u$, `twoClasses` composes this
identification with [orbitEquiv](Orbital.md). A transporter exists to each
of the two chosen matrices by membership in the orbit. Its rational class
is the corresponding value of `twoClasses` by equality of endpoints.
