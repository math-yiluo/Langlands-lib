# Picard component formulas for the line-twisted Kostant centralizer

`KostantPicardFormulasStatement` gives the geometric input from Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73, for the interpolation in §5.5, p. 98. It specializes the cocharacter formulas to the centralizer obtained by outer twist and line bundle twist. It expresses the dual images on points and keeps track of the maps from the cocharacter lattice through modifications.

## The twisted group and the chart

Start with an affine pinned group over a field \(k_0\) in good characteristic and an identification of its root datum with \(R\). An étale torsor under a finite group on \(X_0\) gives the outer twist. The actions on the identified character lattices agree. Take a descended Kostant pair `K`, its centralizer data `C` and a line bundle \(D\) on \(X_0\).

The first conclusion gives a cameral evaluation normalized by the split comparison in outer frames, satisfying the root condition and regularity. The second applies to **every** normalized regular evaluation. Use a twisted Weyl group and a finite étale surjective scheme representing the torsor, with its universal frame. The regular chart `cameralLineChart` on `C.lineGroup D` uses that frame and the dilation of the centralizer.

Let \(X\) be a smooth proper geometrically connected curve over a field \(k\) over \(k_0\), with a map to \(X_0\) over the given field map. Pull back the twisted toral cover, the action, the outer frames, the group and the chart to \(X\). The action preserves the cover map and the chart respects the resulting deck sections. For each smooth relative identity component with inclusion into the pulled back group, there is a unique compatible regular torus chart.

## Geometric components

For that compatible chart and every algebraically closed coefficient field, `SplitPicardFormulas` gives the following on each geometric curve. Choose a parameter, a regular mark, a toral lift and an outer frame above it. Use the inertia and component stabilizer of the split cameral pair determined by the lifts. Both Picard component groups receive surjective homomorphisms from the cocharacter lattice. The maps take a cocharacter to the class of any modification with the specified values in the chosen frames.

For the relative identity component the dual image consists of all points fixed by the component stabilizer. For the full centralizer the inertia group must also lie in the reflection subgroup attached to the dual point. These are pointwise formulas, including the case of characteristic zero coefficients used in §5.5. The statement concerns geometric component groups. Interpolation to a sheaf on the pointed base is a separate step.
