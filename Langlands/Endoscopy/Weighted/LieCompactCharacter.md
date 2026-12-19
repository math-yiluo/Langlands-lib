# Integral ambient conjugation for a ramified Lie factor

In J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, p. 155 (`waldspurger-2009-twisted-weighted-fl`), the element used
in the change of variables belongs to the integral points of the ambient
adjoint torus. Its projection to the adjoint group of the centralizer
acts on the Lie algebra. `LieAmbientPinning.exists_conjugation` constructs
such a multiplier in cocharacter coordinates, by lifting the particular
element used to detect the character.

## Data and conclusion

Use the [inertia data](LieInertiaData.md) of a Lie orbit factor, and write
$S$ for the geometric simply connected group. `LieAmbientPinning` gives a
map $S\to J$ with kernel the centre, and maps of the enlarged pinned torus
$P$ and the ambient torus $Q$ to $J$. The first of these torus maps agrees
with $S\to J$ on the original pinned torus and kills the auxiliary centre.
The ambient evaluation of $E^\times$ on a lattice $M$ is Galois equivariant,
with inertia acting trivially on $M$. Each enlarged cocharacter $b$ has an
ambient lift $m$ in the sense that all their respective Galois translates,
evaluated on the same arguments, have equal images in $J$.

`fixedUnits` consists of the Galois-fixed elements of the subgroup generated
by evaluations on $\mathcal O_E^\times$. Assume that the stabilizer is the
point group of the torus split by $E$, with the positive pairing at $s$,
and that inverse inertia acts on the enlarged twisted lattice by a Weyl
element outside the dual root Weyl group at $s$. Then `exists_nontrivial`
gives $q$ in `fixedUnits` and a geometric lift $t$ of its image in $J$ with
nontrivial adjoint character. When the actions of $S$ and $Q$ agree over
$J$, one obtains
\[
    \Delta(q\cdot X)=\zeta\Delta(X),\qquad
    \zeta\in\mathbb C^\times,\quad \zeta\ne1
\]
for every $X$ in the space of the Lie orbit factor, including points where
it is extended by zero. This uses forward conjugation as on p. 155.

## Proof

Choose a cocharacter $b$ detecting the Weyl obstruction and a fundamental
cocycle. Use the [corrected inertia column](LieInertiaUnits.md) to construct
simultaneously three [lifts](LieInertiaLift.md), in the enlarged pinned
torus, the enlarged twisted torus and the ambient torus. `lift_mem` uses
triviality of inertia on the ambient lattice to prove that the third lift
is fixed and integral. Its projected value equals that of the first lift
by multiplication of the individual evaluation identities. One can thus
apply [the central comparison](LieAuxiliaryConjugation.md) with the inverse
image in $P$ of the projected subgroup of fixed units. Removing the central
adjustment preserves that projection. The twisted defect and the
[torus character formula](LieTorusCharacter.md) evaluate the resulting
adjoint character at the detecting cocharacter. The [Lie orbit transformation](LieOrbitFactor.md)
then gives the formula.

This argument uses the cocharacter lifting hypothesis and does not require
an equivariant section. Identifying the lattices, the inertia obstruction
and the integral model in a given diagram remains necessary for application.
