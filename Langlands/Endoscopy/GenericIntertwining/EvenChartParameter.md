# Standard parameters on the even orthogonal flag chart

`EvenChartParameterStatement` is a p-adic parameter construction for the scalar comparison of AGIKMS v3, Appendix A.6, Lemma A.6.1 and §1.7. The archimedean treatment is separate.

`EvenBlocks.ChartData` collects the matrix conditions on the standard weight spaces used here. For each interval of `Even.chartCuts`, in the orientation `wingAxis`, the positive and negative parameters must have the interval degree and dual classes. With no residual axes the zero-weight degree must vanish. Otherwise the parameter there must come from a tempered even orthogonal packet of the correct degree and discriminant. The conditions record the part of the Levi parameter needed to construct the torus. They impose no occurrence or central character conclusion. In particular an isolated final split axis can be handled by a pair of degree-one parameters.

For either choice of extension bit, assume standardness, the initial positive weights of the path, the block description of the Weil–Deligne pairs and continuity. Take the arithmetic constants and a splitting for the discriminant. The conclusion gives a `PadicClassical.Parameter` with these pairs and this splitting. Its torus also gives `GLBlocks.Coordinates` on each oriented interval sum for the standard matrix at the inverse lift of minus one. This last property allows comparison with the central action on actual inducing representations in a separate step.

The construction is motivated by the decomposition of the dual standard representation into interval pairs and a residual orthogonal space. The latter contributes the splitting sign at the positive final axis. The signed and split diagonal criteria then apply to the returning coroot fibres.
