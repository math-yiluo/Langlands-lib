# A common integral torus for the two connected centralizers

`Langlands.Endoscopy.Weighted.diagramCentralizerModels` proves
[`DiagramCentralizerModelsStatement`](DiagramCentralizerModels.md).
Write $m:M\to G$ for the Levi inclusion and $i:D\to G$ for the inclusion
of the connected centralizer of the twisted point $\eta=x\delta$.
The key choice is to construct the torus **inside the prescribed model**
of the connected centralizer in $M$. The proof then uses the same integral
map, followed by a closed immersion, to place the torus in a model of $D$.

## The fixed groups and their models

[`leviIntersection`](LeviIntersectionProof.md) gives the restriction of the
adjoint action to $M$, a neutral fixed subgroup $k_0:L_0\to M$ for this
restriction, and $f_0:L_0\to D$ with $i\circ f_0=m\circ k_0$. It also gives
reductive models $R$ of $D$ and $N_0$ of $L_0$ with closed immersions into
the original ambient and Levi models. In particular, $R(\mathcal O_F)$ is
the inverse image of the original hyperspecial subgroup under $i$.

For any other presentation $k:L\to M$ of the neutral fixed group,
`fixed_iso` constructs an isomorphism $e:L_0\to L$ over $M$. Both inclusions
are fixed by the Levi action and their sources are connected. Hence
`exists_lift_of_isConnectedFixed` factors each inclusion through the other.
The inclusions are monomorphisms, each being the composite of an open
immersion and a representing monomorphism. Cancellation shows the two lifts
are inverse. Composing the generic identification of $N_0$ with $e$ keeps
its closed integral map into the Levi model and gives an intersected model
for $k$.

Now let $N$ be **any** intersected model for $k$. Set $f=f_0\circ e^{-1}$,
so $i\circ f=m\circ k$. The composite from $N$ through the Levi model into
the ambient model is closed. Indeed, the integral Levi inclusion factors
through the parabolic model, and `relativeParabolicClosed` gives closedness
of the parabolic in the reductive ambient model. In `closed_lift`,
`CentralizerModelReduction.exists_hom_of_isClosedImmersion` uses the generic
factorization to extend $f$ to $c:N\to R$. By `IntegralModel.Hom.hom_eq`,
its composite into the ambient model agrees with the given composite since
their generic fibres agree. `IsClosedSubgroup.of_comp` now gives closedness
of $c$.

## The split-torus centralizer and the common torus

`stable_parabolic` takes the generic fibre of the integral parabolic and
uses the generic identifications to write $m=p\circ l$ with $l:M\to Q$
a Levi subgroup and $p:Q\to G$ parabolic. Precomposing the Levi embedding
with the inverse generic identification preserves the multiplication
isomorphism with the unipotent radical by precomposition on the first
factor (`levi_iso_comp`). The action on $Q$ is the generic origin action
followed by conjugation by $l(x)$. Naturality of conjugation gives
compatibility with the adjoint action through $p$. Cancelling $p$ gives
compatibility with the Levi action through $l$.

The positive exponent supplied by `P.finite` kills the adjoint action by
`CentralizerModelReduction.adjoint_pow_eq_one` and is invertible in $F$ by
characteristic zero. Thus `fixedLeviCentralizer` applied to this stable pair
identifies $f$ with the centralizer in $D$ of a split subtorus.

`reductiveModelTorus` applied to $N$ supplies a maximally split maximal
torus $t:S\to L$, a reductive model $Z$ of $S$, and a map $z:Z\to N$
extending $t$. The generic groups of $R$ and $N$ are connected reductive,
so `isMaximallySplitMaximalTorus_comp_centralizer` gives the same maximality
and splitting property for $f\circ t$ in $D$. The map into $M$ is $k\circ t$.
The equality $i\circ f=m\circ k$ gives the required compatibility.

## Intersection on both sets of points

`IntegralModel.isCommMonObj_group` gives commutativity of $Z$ from its
generic fibre. The closedness part of
`IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus` applies to $z$,
so $c\circ z$ is closed as well. The helper `intersected` applies to the
four closed maps from $R$ to the ambient model, from $N$ to $R$, and from
$Z$ to each of $N$ and $R$. For each map, `Hom.integralPoints_eq_comap`
gives the inverse image equality on rational points.
[`unramifiedUnit_eq_comap`](GeometricFixedCosetProof.md) gives it for
unramified integral subgroups inside the separable-closure points, using
injectivity of the inclusion of the unramified integers into the separable
closure to factor integral points through the closed immersion. The same
two equalities justify the earlier existence assertion for the transported
model of $L$.
