# The exceptional equation when the full induction has one open cell

`ExteriorCellStatement` treats the exterior action at a signed place.
The source is AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem 1.8.1(1),
p. 27, and §2.1, pp. 34–38. The calculation concerns the full orthogonal
group. In Remark D.2.2, p. 182, the Appendix D distributions instead use
connected tests and the corresponding component indices.

For a full orthogonal Levi meeting both components, two independent
Whittaker functionals can occur on one inducing representation. Indeed,
Lemma 2.1.1(b) gives dimension two for a generic representation with
reducible restriction, and §2.1 gives heredity for this case. The signed
word and the residual component enter separately into the ambient
component. Thus we track the total dimension on the residual packet
without prescribing how it is distributed among the occurrences.

Fix a signed source $S$ at $P$. The hypothesis `S.ExteriorCell` asks for
an even orthogonal ambient group with the word component plus the Arthur
element outside the plus subgroup, and a packet splitting for induction.
Take an exterior involution $\delta$ preserving a datum $(U,\chi)$ with
$U$ in the identity component. Assume `DetectsOuterGeneric` for the
ambient endoscopic distribution and at most one independent functional
on each ambient packet representation. On the inducing side assume full
Bruhat heredity geometry `Cells`, smoothness of every inflated inducing
representation, and finite dimensional residual functional spaces with
sum of their dimensions over packet occurrences equal to two.

For each inducing class with a nonzero product functional, choose a
single generic realization and lift. The representative is the table
representative multiplied on the left by the image of $(1,S.\varepsilon)$.
`ExteriorEquations` requires the representative to be exterior. Its
normalized operator $T$ is taken before applying the inducing equivalence.
Use a common Jacquet cell $C$ with long representative in the identity
component, and the conjugate parabolic and cell $C'$ under $\delta$.
Conjugation must identify the integration domains and their measures.
Require smoothness, closedness of the parabolic and cell domain, the
open embedding of the cell, and open kernel of the restricted character.

For every nonzero inducing functional $\omega$, the hypothesis is the
exceptional equation for the two continued Jacquet values

$$\Lambda_{w,\omega}\,T = \Lambda_{\delta,\omega}\,L(\delta).$$

Here $L(\delta)$ is left translation to the conjugate parabolic model.
The continuation data may vary with $\omega$.

The conclusion `P.OuterData` includes the total dimension two on the
full inductions, counted with residual occurrences. For every induced
class $c$ and every $(U,\chi)$-functional $\ell$ the actual paired
self-intertwiner $S_c$ satisfies

$$\ell(S_c I_c(\delta)y)=\ell(y).$$

The right action $I_c(\delta)$ in this conclusion is essential. The
statement is conditional on the exceptional comparisons, the residual
count and the other inputs above.
