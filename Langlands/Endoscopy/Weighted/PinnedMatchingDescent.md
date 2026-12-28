# Descent of the rational matching locus

This is an assembly of the matching constructions for Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.1–5.4, pp. 147–154. The ambient datum is a `TwistedLeviModel` with the pinned Levi and geometric target of `PinnedMatchingLocus`. The row identifies the original diagram test, including its neutral subgroups. The pinning of the Levi torus, the root norms on the Levi and the geometric position of the ambient pinning are inputs. `ReferenceEndoscopy` is the root and coroot formula on the original tori. `AmbientRegular` requires commutativity of the ambient twisted centralizers on geometric torus lifts of the target.

## Cases

`GeometricTarget.matching_descent` uses three explicit auxiliary statements. `TorsionCoordinatesStatement` supplies torus coordinates in the unramified alternative. `DiagramPinnedFormStatement` realizes a finite-stage based action by a quasi-split group. `DiagramTwistedSupportStatement` gives the signed weights of the translated automorphism. The argument uses the group bounds obtained by `bounds_of_norms` from the twisted model and the Levi root norms.

* For a noncompact target, `noncompact_diagram` excludes every ambient rational conjugate of every match from the twisted unit. Each integral and the transferred sum vanish.
* `empty_matching` applies when the diagram locus is empty, without choosing a diagram or requiring compactness. It transfers emptiness to both descriptions of the locus and gives vanishing of the coefficient and sum. For an empty torsion diagram locus, `no_torsion_diagram` also proves the premise.
* For a nonempty compact row, `compact_diagram` gives a Jordan decomposition and a nonempty torsion diagram locus. If there is no integral position, every rational conjugate in the stable class fails the neutral centralizer model test in the sense of `RamifiedClass`. This alternative does not assert vanishing of a ramified transfer.

## Descent at an integral position

`descent_at_position` works at any such position and does not use the torsion coordinate statement. The original pinning induces the based action and lift via the Levi intertwining equation. `AmbientRegular.toral` supplies the fixed tangent condition. `Base.tests` transports the group and torus actions by the same conjugator. The two centralizer tests give the chambers and neutral subsystem. `comparisonOfSubsystem` uses the original pinning itself, as recorded by `MatchingDescent.original`. Applying `RootComparison.exists_matching` with `diagramMatchingClasses` gives the family on that position. The field `charts` identifies its Lie data with those constructed from the root comparison.

For `R : W.MatchingDescent j hp p I`, put `S = R.matching` and `A = S.descent`. The following projections describe the result.

* `A.face` and `A.integral` record the face in the original group and the maximally split torus extending into the centralizer model. `IntegralPosition.extends_twist` compares this position with the intersected model after correction of a transporter.
* `A.parameter_iff` characterizes the stable Lie class and the central shift. `A.transfer` uses the isogeny from the first simply connected datum to the second, with the torus projection specifying the inverse push as in §5.3, p. 151, (1).
* `S.product` uses all twists and Lie representatives. `S.covers` gives a pair above every rational class. `S.phi` restricts to the twists meeting the Levi unit. Theorems `S.retained_iff`, `S.discarded` and `S.retained_count` give support exclusion and the full and restricted fibre sizes \(h/[Z_M(\delta)(F):M_\delta(F)]\) on retained classes, with \(h\) the number of surviving twists.
* `A.covered.matching.twists.classEquiv` is the class bijection (4). For `J = A.covered.refined`, `J.ordinaryEquiv` and `J.largerEquiv` give the two ordinary labelings. `J.coverEquiv` gives the simply connected representatives of (5)–(6) with the inverse transporter \(a^{-1}X_{\rm SC}a\), as detailed in `CommonClassQuotient`.
