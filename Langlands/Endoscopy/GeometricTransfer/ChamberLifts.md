# Local chamber coordinates from a single stage of representatives

This gives a sufficient condition for the local Taylor model and the
description of the supported dual in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.5.2, pp. 121–125.

Fix an orbital space `A`, a support set `S`, and a filter `L` of regular
indices near that support. `Cutoffs.localize_eq` uses `Cutoffs.germKernel_eq`
to show that agreeing along `L` implies equality in the local quotient.
`local_t1` proves separation of the quotient using closedness of the
submodule defining it.

`Chamber.Stage charts P L` describes a continuous linear map $P$ from a
space $E$ of representatives to the orbital quotient. It has two conditions.

* Every orbital test agrees along `L` with the image of a representative.
* For every zero neighborhood in $E$, some order $N$ suffices so that if
  all chart expansions of $Px$ vanish through $N$, one can find $y$ in
  that neighborhood with $Py$ and $Px$ agreeing along `L`.

Assume `A.Cutoffs S L`, finitely many finite-dimensional charts with rays
over `S`, and a complete first countable complex topological vector space
$E$ with its additive uniformity. The first condition gives surjectivity
after localization. `Chamber.through_detect` turns the second condition
into `JetLifts.SmallLifts` for the countable sample map. Thus
`Stage.coefficients` constructs a closed presentation on `A.Local S`.

By injectivity and `sampled_zero`, `Stage.full` identifies vanishing in
the quotient with vanishing of every homogeneous term. `Stage.span_samples`
shows that the sample functionals span `A.supported S` algebraically.
It first uses annihilator duality on the closed presentation, then pulls
back along localization. Existence of the stage, its shrinking property,
the chart data, and the cutoffs are inputs to these conclusions.
