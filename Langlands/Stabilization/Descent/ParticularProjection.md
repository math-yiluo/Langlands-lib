# The pinned position and the ordinary projection

`ParticularProjectionStatement` states a conditional identification of the
ordinary index in the maximal term of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VII.9.7, pp. 931–932. It isolates the
part of VII.5.1–5.3 that uses the semisimple element of the datum. This
module gives the statement and the coordinate conventions.

## The position at the family representative

Use the torus representatives of VII.5.1, p. 812. Fix a matrix twist `M`
and a distinguished global datum `D₀` with twisted element `M.lift`. The
ambient dual centre is assumed trivial. Let `x` carry the family datum at
`j` to `D₀` by global equivalence. In particular it conjugates the whole
extension, and the possible central factor in the equation on elements is
trivial. The resulting `Position` has this same `x` and torus component
$s=1$ in $M.j(s)M.\mathrm{lift}$.

The section `b` of the forgetful map can be chosen by `K.onto`, or fixed
in advance for the Weyl transport of raw pairs. `Position.mark` assigns
this position's torus component to $b(\mathrm{inl}\,j)$, leaving the other
tags unchanged. It supplies the base coordinate when **choosing** the
torus representatives. It gives no invariance of an existing projection
under arbitrary changes of its tags. For the torus conjugator $y$, the
new component is $ys/\widehat\theta(y)$ by the convention in
`MatrixTwist.conjugates`. Only this consequence of torus conjugacy is
needed in the statement. The component equation alone does not compare
the Weil extensions.

## Reading the ordinary index

In VII.5.2, p. 815, the image $\bar s$ belongs to the adjoint torus of
the dual centralizer group. The endoscopic datum is ordinary, with dual
group the connected centralizer of $\bar s$ and a split extension over the
Weil group. `Labels` records this datum on the actual indices `C.Y.H`
using `StandardEndoscopicDatum` in a common matrix L-group `D`. It
requires that the pair of element and subgroup distinguish those indices.
The map to the adjoint torus followed by its matrix embedding is used only
as a homomorphism invariant under the dual twist. `Labels.Reads` expresses
the formula for $\bar s$ at **every** admissible triple for the given map
`C.π` of VII.5.3, pp. 817–818.

For a triple at the chosen base point this formula gives $\bar s=1$,
including when the tag differs from the pinned component by the displayed
torus coboundary. Connectedness of `D.dual` gives the entire dual as
kernel. Splitting over the Weil group then gives all of `D.group`.
Faithfulness identifies the projection with any specified index `h₀`
exactly when the latter has element one.

The comparison data, their faithful labelling and the formula for the
chosen tags are hypotheses. `DescentComparison.Data` by itself does not
specify these coordinates. The statement does not assert existence of an
admissible triple, a realization on test functions, or a count of the
fibre. The expansion, comparison, places, and triple in the conclusion are
the given ones.
