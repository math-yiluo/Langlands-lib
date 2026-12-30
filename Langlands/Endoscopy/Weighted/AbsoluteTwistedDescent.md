# Absolute twisted transfer on a regular descent row

`Unramified.AbsoluteTwistedDescentStatement` gives a comparison with explicit data for the step from (5) to (6) in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 154–155. It uses the group factor of §2.7 with the common scale and reciprocal component index removed. The discriminant is outside this factor.

## Data and scope

The field is a nonarchimedean local field of characteristic zero. The `TwistedLeviModel` includes the bound \(p>N(G)e_F+1\) in the rank and dimension formulation `WaldspurgerGroupBound`, reductive integral models, a Levi in a parabolic over the integers, and the action of the twisted hyperspecial origin preserving these data. `PinnedField` and `Correction` specify a finite unramified field and the torus correction used for the diagram.

The statement requires **\(p>2\)** through `FullTransfer.roots.odd` for each twist, even if there are no doubled roots. There is at least one twist by `SurvivingClasses.pos`. In positive dimension this follows from the dimension inequality, since \(\dim G\cdot e_F\geq 1\). At rank and dimension zero the Library convention in `RootBounds` gives \(N(G)=0\), so the numerical bound allows \(p=2\). That case is excluded here.

A geometric target, a pinning and a regular row specify the diagram locus over \(\gamma\). `SurvivingClasses` gives the surviving labels and the exclusion of the other classes. Each twist comes with `ExponentialPosition` and `FullTransfer`. These supply the exponential row, the simply connected cover, the shift, the matched tori and root conditions, integral data, the ambient character restriction and the reading of the adjoint group factor by the pinned root product and pairing. `AmbientIntegrals` supplies the character and the measures. Neutral centralizers are required to respect conjugation.

In addition to odd residue characteristic, `RootConditions` supplies an integer \(n\) prime to \(p\) annihilating the semisimple point \(\epsilon\), so \(\epsilon^n=1\). The root characters are tame and trivial on nonzero arguments for asymmetric orbits. These conditions are separate from the unramified doubled-root test below.

The comparison is conditional on these realizations. In particular, the statement does not construct all such charts or establish the existence of the arithmetic calibration for every unramified datum. It requires neither a value for the relative constant nor a comparison of the group and Lie factors as input.

## Representatives and absolute normalization

Every diagram point whose ambient class meets the twisted coset moves by Levi conjugation to a surviving source. For each twist \(y\) and source index \(x\) the statement realizes that source by a diagram point and gives
\[
  \Delta(\gamma,\phi(y,x))\,\omega(t)
      =\kappa_y\,\Delta_y(\bar Y,t^{-1}X_{\rm SC}t).
\]
Here \(t\) is `scOrbitTransporter` of a refinement class and the character uses its ambient image. The constant `multiplier` belongs to the twist alone. The third clause identifies the Lie point with the inverse translate read in the covering coordinates and identifies its image with the point in the integral presentation. For **every** move \(a\) from an arbitrary diagram point to this source, the character at that point uses the ordered product of \(a\) and the image of \(t\). This keeps the inverse convention of the integral in both occurrences of the Lie point.

At a surviving source the group factor equals `LeviReading.product`, with the absolute extensions and inverse pairing of Mœglin–Waldspurger I.6.3. With `HyperspecialLifts`, at every represented pair it is the adjoint factor times the extension on the source divided by the extension on the target. The extensions use the specified hyperspecial origins as in I.6.3 (13), p. 164.

The fifth clause uses the endoscopic root norm table, those lifts, an integral position for the Jordan torsion part and `BarredRoots` at its centralizer. For each twist it takes a reduction to the covering Levi with `ArithmeticPinning` and a `Calibrated` reference. This includes the pairing compatibility on extendible cochains, the integral geometric lift, the dual inertia data and period coordinates, directly or after transport between frames. Under these hypotheses \(\kappa_y=1\).

For the halved geometric data of Mœglin–Waldspurger I.2.2, the division by two in Waldspurger's *Errata*, §2, changes the explicit type 3 term. With the same lifts, the original absolute product equals `correctedProduct` times the product of the doubled-row characters at two. In the calibrated comparison the corrected product alone gives the same identity exactly when this multiplier is one. `UnramifiedDoubled` suffices, including the unit test on two. The statement retains the multiplier without that test.

## Ramified transformation

The last clause uses the original endoscopic parameter, a Jordan chart for each twist and ramification of each indicated centralizer torus. It requires no integral position for the target. Each integral character is nontrivial. Each integral element permutes the refined indices compatibly with the rational image orbits and multiplies both the Lie factor and the character-weighted group factor by its character value. The representatives of the initial and final diagrams may be chosen independently. The transferred sum of the row vanishes.
