# Moving the absolute comparison to contributing diagrams

This is an application to the passage from (5) to (6) in Waldspurger §5.4, pp. 154–155. It uses the absolute normalization of Mœglin–Waldspurger I.6.3 (13) as in `PinnedArithmeticTransfer`. It keeps the input full transfer and row hypotheses explicit.

`GeometricTarget.Contributes` tests whether the ambient conjugacy class of the rational Levi coordinate meets the twisted coset. For a diagram on a complete row satisfying this test, `exists_source` takes its original label. If no surviving pair had this label, the coset test would contradict the exclusion property of `SurvivingClasses`. Composing conjugacies and using injectivity of the Levi inclusion gives a rational Levi conjugator from the given diagram point to a surviving source.

For any such conjugator, `to_source` uses the diagram at the original point. The neutral subgroup and the full centralizer are both transported by conjugation by the inverse, so their relative index is unchanged. The conjugation law for the original value puts the character in the numerator. In `weighted` the right conjugation to the source comes first, followed by the transporter of the refined orbit. Multiplicativity identifies the result with the shifted group term.

`compare` gives the comparison for every such choice and identifies the integral point with the image of the Lie representative. `all_contributing` chooses the twist, class and conjugator once, before quantifying over the refinement. The multiplier depends only on the twist. `HyperspecialRow.all_normalized` applies arithmetic calibration for the family to set that multiplier to one.

`ramified` works without the hyperspecial row's integral position. Given the regular fibre, Jordan pinning, torsion coordinates theorem, root norms, absence of a position, unramified second torus and neutral root test, it obtains ramification of the first torus and hence a nontrivial character. The permutation of refined orbits transforms the Lie factor and the weighted absolute group factor by this same character, allowing independent diagram representatives before and after the permutation. The argument uses the action on the shifted Lie points in `PinnedFullTransfer`.

The family, its exponential positions and full transfer data are inputs. The normalized case also requires arithmetic reductions and direct or transported integral calibrations. This calculation does not establish existence of these data for all group inputs.
