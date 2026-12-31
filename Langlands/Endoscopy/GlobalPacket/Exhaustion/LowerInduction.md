# Lower discrete support and arithmetic transport

`LowerInductionStatement` assumes `HeckeRanks.Below` the standard degree
$n$ of a simple stage $G$. Any smaller `HeckeLower` datum $L$ with
`Selected` has a linear parameter $\xi$ of radius $L.t$ and class $L.c$
whose closed fibre **inside the discrete space** is nonzero.

For a fixed arithmetic source $S$, ordinary Levi model $H$ and level
display $J$, the second assertion starts with `LowerInducing`. This is
the block rule of `HeckeLevi.Inducing` with two extra requirements on
its witnesses for each selected inducing part.

* If the residual term is empty, the empty set of blocks must pass the
  target test `Fits`.
* If the residual term comes from a selected lower group, it must have
  `LowerTransport`. This requires some lower target and source on the
  same GL field and cuspidal data. The lower closed fibres vanish off
  that source's admissible range. For each fitting lower block set of
  the lower degree, relabelling the embedded parameter by $L.\tau$ must
  give an embedded block set passing the upper target test.

The conclusion gives both `HeckeLevi.Inducing` and `ResidualInducing`.
The latter identifies the arithmetic support of the inducing term when
used with `ResidualSupportStatement`.

This internal reduction for Arthur, §1.5, Theorem 1.5.2 and Mok,
arXiv:1206.0882v5, §2.5, Theorem 2.5.2 uses the lower support argument
of `HeckeInduction` and the isotypic description of the discrete part.
The lower vanishing condition is available from `CountedConclusion` for
the lower source on the indicated display. Compatibility of the chosen
targets and relabelling is a separate arithmetic hypothesis. No vanishing
on the degree $n$ discrete space enters the assumptions.
