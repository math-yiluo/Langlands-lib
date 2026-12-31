# A common central restriction in pinned coordinates

The torus equation in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.10(5)–(6), pp. 13–14, and the
central map of I.1.7(1), pp. 10–11 are used together in the deformation
of II.4.4–8, pp. 303–309. `PinnedCenters` separates the geometric and
orbital data from the choice of a matrix, root arrangements and
integral computations. `eq_iff_regular` is a conditional comparison for
these data over a nonarchimedean local field of characteristic zero.

## Changes of torus coordinates

Write $k,j$ for the two central torus maps into the pinned tori and
$L$ for `W.lattice` on their ambient character groups. In each chart
`DiagramCoordinates.PinChange` gives isomorphisms $u,v$ from the
pinned tori to the two chart tori. Composing with the group inclusions
on the central subtori agrees with the pinned inclusions. For the chart
map $\xi$, the pullback of $v^{-1}\xi u$ is $L$.

Assume that restricting $L$ by $k$ gives the pullback by the matrix $D$
after restriction by $j$. `PinChange.restriction` proves equality of
$v^{-1}\xi u k$ and $jD$ by testing all characters of the split target
torus. Postcomposing with $v$ and the chart inclusion gives the target
condition of `DiagramCoordinates.Restriction`. The source condition
follows from the hypothesis on $u$. Thus a single matrix controls all
charts. `compatible` applies this result to the torus points, using
`central_point` on the source and the origin coordinate on the target.

## The comparison

The point models include ordinary and stable orbital integrals in the
chosen Haar measures, a central motion on the stable space and transport
of the rational orbits over each stable index. The geometric hypotheses
include a pinned Levi with folding, the identification of the Levi with
a torus centralizer, the target pinning and its central motion, the
semisimple representatives, continuity in the affine coordinates and
the diagram atlas with its changes of coordinates.

Given the restricted character identity, a pair of arcs, and containment
of the source adjoint roots in the source arrangement, `eq_iff_regular`
uses these hypotheses to build `ArcTranslations`. The point translations
and compatibility of the diagrams translate the full Levi rows. The
folded pinning and the representative for each class supply the geometric
action by `PinnedLevi.geometricAction`.

The remaining inputs are auxiliary rows with class lifts, matched slice
charts and projected charts for the original ordinary form and every
auxiliary ordinary form. `MatchedSlices.germs` uses the equisingular
slice calculations with the local lifts on those same rows. For the
moving integrals, `twistedRootRestriction` and the dimension bound of the
induced datum give chart descent from the projected charts. The class
lifts turn the auxiliary calculations into `UnitMotion`. The result now
follows from `ArcTranslations.eq_iff_regular`. The theorem gives no
existence assertion for the pinned models, the charts or the arcs.
