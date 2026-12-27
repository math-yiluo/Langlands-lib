# Two-cell comparison for the Arthur packet operators

`ArthurBranchesStatement` gives two applications of the Jacquet comparison
to the signed inducing classes of a `TablePlace`. AGIKMS, Appendix D.2,
pp. 181–182, uses two results together to obtain the action on the
unique generic constituent. Theorem 1.8.1(1), p. 27, compares Jacquet
functionals on the induced representations. Lemma 6.3.1, pp. 106–107,
identifies the paired extension on the inducing space for a maximal
parabolic by testing the twisted character identity. The statement
here keeps the analytic comparison and signed inducing data separate.
The two-cell distinction comes from restricting an induction to the
identity component when the parabolic lies inside that component.

Fix the packet realization \(Z_c\) and its `ArthurOperatorData` for each
class \(c\). `TablePlace.SignedSource.Charts` ranges over classes with
nonzero inducing Whittaker space. In each such class it uses a lift \(u\)
given by multiplying the packet representative on the left by the
specified residual Levi element. This shift preserves the pullback
parabolic. `ShiftedCharts` asks for the `ArthurTranslation` data on the
reindexed packet section with the lambda factor of the original lift.
The long representative is in the chosen subgroup \(H\), and the chart
has the closedness, open embedding and open kernel needed to test
Jacquet values. All nonzero inducing forms use this same chart. When
the translating element \(\delta\) is outside \(H\), so is the shifted
lift. The hypotheses include the meromorphic integral comparison and
the pinned steps on an accumulating set.

* **Ordinary action.** Here \(\delta=1\). Assume `OrdinaryCells` and
  either the trivial split endpoint of degree zero or at most one
  Whittaker dimension on each residual representation. Heredity gives
  one copy of the inducing line in the full-cell case and two copies
  in the connected-cell case, whenever the induced space has a
  nonzero functional. The conclusion is `Ordinary` and `GenericActions`.
  Thus the given self-map fixes every Whittaker functional and satisfies
  `FixesGeneric` for the full families and the connected families with
  the specified selection and character compatibility.
* **Exterior action.** Take \(H\) to be the identity component and
  \(\delta\) the involution from `ExteriorDatum`. Assume that datum,
  a splitting and the indicated cell and smoothness conditions.
  At positive residual degree the connected line hypotheses count two
  Whittaker dimensions in total. They may occur in a single residual
  representation. At the trivial split endpoint assume a nonempty
  residual packet and a parabolic inside \(H\). The two translates of
  the connected cell then account for the two dimensions. Conjugating
  the source Jacquet value with its image measure produces the
  exceptional equation. The conclusion gives `Exterior` or
  `ExteriorCell`, together with `OuterData`.

The result uses the supplied signed source, regularity and analytic
comparison data. Exterior detection and the ambient dimension bound
are inputs through `ExteriorDatum`. The exterior conclusion retains
the component translation in the operator comparison.
