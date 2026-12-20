# Descent of the regular pinned orbit

`Langlands.Endoscopy.Weighted.rationalPinned` proves
[`RationalPinnedStatement`](RationalPinned.md). For a compatible pinning of
$M$ over $K=F^{\mathrm{sep}}$, assume the Weyl order is invertible in $K$.
Fix integral scales $c_a$ on the simple roots, constant on Galois orbits
and invertible in $K$. Each regular parameter then has one $M(F)$-orbit
of rational representatives satisfying `RationalPinned.Represents` for
all its toral lifts. This is the field-level orbit construction motivated
by the use of Kostant lifts in Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, Remark 2.3 and §§2.11, 16.6.2. The conclusion
here concerns rational representatives and does not assert the existence
of an integral section.

## The negative simple tangents

`pinnedCell` supplies linked root maps. For any such family, let $E_a$ be
the pinned vector, $F_a$ the tangent of the negative map and $C_a$ the
coroot tangent in the ambient Lie algebra. The positive tangent multiplied
by $c_a$ equals $E_a$. Thus `LinkedRoots.bracket_eq` gives
\[
 [E_a,F_a]=c_a C_a
\]
in `negative_bracket`.

Each simple root supplies a Weyl reflection of order two, so
`PinnedOrbit.two_ne_zero` gives $2\ne 0$ whenever such a root occurs.
Since $[C_a,E_a]=2E_a$ and $E_a\ne 0$, the right hand side $c_a C_a$
is nonzero. Any vector $y$ in the opposite root space satisfying the same
bracket equation is therefore nonzero. By `finrank_pinnedRootWeightSpace`
this space is a line, so $F_a=s y$. Comparing brackets gives $s=1$.
This proves `negative_unique`, and summing gives `lowering_eq` for any
two families with the prescribed scales. When the base is empty the sum
is zero and no restriction on two is needed.

## Galois invariance

For $\sigma\in\operatorname{Gal}(K/F)$ write $b=\sigma a$ for the image
under the ordinary action. The lemma `negative_weight` applies
`RelativeRoot.galois_mem_actionWeightSpace` to the conjugation action of
the torus. It places $\sigma F_a$ in the weight space of $-b$.
The lemma `coroot_transport` computes $\sigma C_a=C_b$ by evaluating
character differentials on the torus before applying its inclusion in
$M$. In the transported character the coefficient is the image under
$\sigma$ of the old coefficient, by `KostantGalois.tangent_character`.
That coefficient is the integral character-coroot pairing, which the
root datum automorphism preserves. The toral tangent equivalence detects
equality on these coefficients.

The pinning gives $\sigma E_a=E_b$. Semilinear transport preserves the
bracket and takes the scalar $c_a$ to $c_b$ by integrality and invariance.
Thus `negative_unique` identifies $\sigma F_a$ with $F_b$. Reindexing
the sum by the permutation of the simple roots proves `lowering_fixed`
for $f=\sum_a F_a$.

## A single rational vector for every lift

Choose a regular toral lift $X$ of the parameter. Its Levi coordinates have
unit discriminant, so `RationalKostant.cartan_of_unit` gives a regular
Cartan point $z$ with those coordinates. Write $H=z.\mathrm{vector}$.
In `descend_cell`, `RationalKostant.chart` supplies the inverse base change
equivalences. Under them the Galois translate of $H+f$ is $H'+f$,
where `RationalKostant.stable` gives the coordinates of $H'$ using the
specified actions on characters and coefficients. The translated lift
represents the same parameter. Hence `LeviCoordinates.orbit_iff` gives a
Weyl element relating the two Cartan points.

Now `PinnedRadicalStatement.descend` applies with `pinnedCell` and
`PinnedRadicalProof.pinnedRadicalStatement`. The unique positive
unipotent elements carrying each translate of $H+f$ back to $H+f$ form
a locally constant cocycle. Writing this cocycle as $g^{-1}\sigma(g)$
makes $g\cdot(H+f)$ fixed in the chart. This gives a rational vector $y$
whose extension belongs to the cell $\operatorname{Ad}(U^+)(H+f)$.

For any other lift, `common` uses `RationalKostant.unit_of_orbit` to
construct its regular Cartan point. The Weyl comparison and
`PinnedCellStatement.translate` put the same $y$ in its cell.
`RationalKostant.stable` supplies the required Galois coordinates for
this lift as well. `PinnedCellStatement.transport` gives a group element
carrying its Cartan vector to the image of $y$. Passing this equality to
`RationalKostant.transporter` gives the conjugator in the reverse direction
and the formula for its inverse in the original group coordinates.
Finally, comparing any two rational solutions at the initial lift,
`RationalPinned.move` gives an element of $M(F)$ carrying one to the other.
