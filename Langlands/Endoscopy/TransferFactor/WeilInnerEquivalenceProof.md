# Equivalence invariance of the relative transfer factor for an inner form

`Weil.innerFormRelativeFactorEquivalenceCharZero` proves
[`Weil.InnerFormRelativeFactorEquivalenceCharZeroStatement`](WeilInnerEquivalence.md).
Fix a geometric inner twist $\psi:G'\to G$ over a nonarchimedean local
field of characteristic zero and two matching pairs with strongly regular
points of $G'(F)$. For an equivalence $x$ from $D$ to $D'$, conjugate the
dual embedding $j_H$ and both Weil sections $s_0,s_H$ by $x$. The two
relative values agree whenever both are witnessed. This includes $D'=D$
with the points of $H(F)$ fixed.

This is the equivalence assertion at the end of Langlands–Shelstad,
*On the definition of transfer factors* (1987), §4.4, p. 34, in the matrix
presentation of [`EndoscopicDatum.IsEquivalence`](../Data/Basic.md).
Here $x s x^{-1}=z s'$ with $z\in Z(\widehat G)$. The proof uses this
centrality, so it covers only this case of the multiplier condition in
§1.2, pp. 5–6. We use the relative invariant of §3.4, p. 26 and the
normalization of §3.7, p. 28, as encoded in [InnerForm](InnerForm.md).
Writing $Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$, the value is
$$
\frac{Q_1}{Q_2}\,\langle\operatorname{inv}_{12},s_U\rangle.
$$

## Transport of the two choices

The fixed Weil transfer data are assumed for $D$. Start with the witnesses
for the value $r'$ for $D'$. The relative cocycle supplies two conjugators
carrying the images under $\psi$ to the chosen points of $G$. Applying
`centralizerLeTorus_of_inner` and `isStronglyRegularPoint_imageInG` shows
that each point of $G$ is strongly regular. Apply
[`EquivalenceTransport.pull_choice`](WeilDatumEquivalenceProof.md) at
each point. The resulting choices for $D$ preserve both products $Q_i$.
The central multiplier restricts trivially on the simply connected
preimage tori, so the old and new dual torus elements have the same
restrictions there.

## The relative pairing

Keep the quotient $U$, both maps to it and the cochain $u'$ from the
witness for $r'$. For each $w\in\mathbb C^\times$, transport the witnesses
of `IsDeltaIIIOneRelValue` in both directions. Use the same class in
$H^1(F,U)$ and the same fixed dual element $\kappa$. In `IsSUElement`,
only the two equations for the restrictions of $\kappa$ involve the dual
torus elements. The restriction equalities above give these equations
on either side. The conjugating isomorphisms and the lattice map $\varphi$
are unchanged, so the same proof of triviality on the saturated lattice
applies. The pairing of the class with $\kappa$ still gives $w$.

Thus the two predicates on $w$ are equal. This transports the existence
witness and gives equality of the values selected by `deltaIIIOneRel`
by congruence, without needing a separate uniqueness lemma. Substituting
these equalities realizes $r'$ for $D$. Finally
[`Weil.Inner.independence`](WeilInnerIndependenceProof.md) compares that
witness with the original one for $D$. The cochains realizing $\psi$,
the quotient presentations and all other auxiliary choices may differ
in this last comparison.
