# Proof of the reduction of ordinary bounds to integral charts

This module proves `OrdinaryBoundsReductionStatement` (module
`Langlands.Endoscopy.LieTrace.OrdinaryBounds`) as the theorem
`OrdinaryBoundsProof.ordinaryBoundsReduction`, exported to the namespace
`Langlands.Endoscopy.LieTrace`. It assumes `ChartCutoffStatement`,
`ChartCompactnessStatement`, `TorusChartsStatement`, `SemisimpleRepsStatement` and
`DiagramFibresStatement`. Together these imply `OrdinaryBoundsStatement`, which
supplies finite orbit transversals and support bounds for the ordinary part of
`ComparisonReductionStatement`.

## Transport of integrality

The transport lemmas use torus charts (`TorusChart`). A regular chart enters through
`RegularChart.toTorus`, which keeps its torus and coordinate. `value_eq` rewrites
`TorusChart.value` through `Lie.kernelFieldExtension`. For a
homomorphism $f$ of chart tori carrying one chart coordinate to the other, `value_comp`
shows that the differential of a character $\alpha$ at the second coordinate equals the
differential of $\alpha \circ f_K$ at the first. The proof commutes coefficient extension
with the map of Lie algebras (`Lie.kernelFieldExtension_target`) and takes the second
dual-number coefficient in `Lie.characterValue_comp`.
Hence `integral_of_hom` transports `TorusChart.Integral` along
such $f$, and `integral_iff` gives an equivalence for an isomorphism, using its inverse,
which carries the second coordinate back to the first. `diagram_integral_iff` applies this
to the two torus isomorphisms of a diagram `C.Diagram y x`, from the regular charts of $x$
and of $y$ to the regular chart of the middle element in $\mathfrak s(F)$. Both ends have integral
charts for exactly the same scalings.

`algebraMap_integral` and `integral_mul` show that integrality after scaling by $b$
persists after scaling by $ab$ for $a$ in `𝒪[F]`. `exists_uniform` covers a compact set
by finitely many of the open sets $U_b$ of `ChartCutoffStatement` indexed by nonzero
$b$ in `𝒪[F]`. The product $c$ of these scalings is nonzero. If a rational conjugate of $x$ belongs
to the compact set, invariance gives $x \in U_b$ for one of these $b$. Every torus
chart of $x$ is then $b$-integral. The product of the remaining scalings is in
`𝒪[F]`, so `integral_mul` makes the same chart $c$-integral.

## The main theorem

Let $G$, $S$ and $H$ be connected reductive groups over a non-archimedean local
field $F$ of characteristic zero with algebraic closure $K$. Let $C$ and $D$ satisfy
`OrdinaryGeometry C D`.

### Rows and finite fibres

The rows of $D$ are `C.Rows`, so each row element $y$ is conjugate over $K$ into
the Lie algebra of the pinned torus of $H_K$, which is a maximal torus
(`C.pinH.toSplitPinning.isMaximalTorus`). `TorusChartsStatement` gives $y$ a torus chart.
This step uses no regularity of $y$ in $H$.

The image relation of $D$ is the existence of a diagram. Thus `DiagramFibresStatement`
gives finite transversals of rational orbits in each forward fibre over a row $y$ and
each reverse fibre over a regular $z$ in $\mathfrak g(F)$. `SemisimpleRepsStatement`
applied to the chart of $y$ gives a finite transversal in its stable class. For every
$w$ in the reverse fibre, the diagram supplies a regular chart of $w$, hence a torus
chart, so the same argument applies to its stable class. This proves `OrdinaryFinite`.

### Cutoffs

Given a compact set in $\mathfrak g(F)$, `exists_uniform` gives a nonzero $c$.
Take the clopen set $U_c$ in $\mathfrak h(F)$ from `ChartCutoffStatement` for $H$
and select exactly those rows whose element $y$ lies in $U_c$. The following
properties give `AdmitsCutoffs` for every choice of rational orbit transversals.

- If a source point $x$ has a rational conjugate in the compact set, its regular chart
  in a diagram from $y$ to $x$ is $c$-integral. By `diagram_integral_iff` so is the
  regular chart of $y$ in that diagram. Thus $y \in U_c$ and the row is selected.
- For a selected row the regular chart of $y$ in any such diagram is
  $c$-integral, so the chart of $x$ is too. Since $x$ is stably conjugate to itself,
  `ChartCompactnessStatement` for $G$ bounds all selected source points up to
  rational conjugacy.
- The torus chart of each selected $y$ is $c$-integral since $y \in U_c$.
  `ChartCompactnessStatement` for $H$ therefore bounds the union of their stable
  classes up to rational conjugacy, even for rows without a diagram.
- A rational conjugate of a point of the stable class of $y$ lies in $U_c$ exactly when
  $y$ does, since $U_c$ is invariant under rational conjugation and a union of stable
  classes.
