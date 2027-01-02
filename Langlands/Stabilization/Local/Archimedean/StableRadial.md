# The stable weighted orbital differential equations

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.2.1, pp. 1001–1005, treats a quasi-split group with inner twist. `StableRadial` carries out one step of the induction on the dimension of the simply connected group. Work on a common regular torus chart as in `DifferentialSystem`. In the application `S.integral M G` is the stable weighted orbital integral and `S.Op` consists of differential operators on the chart. The germ detection hypothesis on diagonal integrals belongs to `S`.

For each Levi interval let `T M G` index the proper elliptic parameters, with `weight` the endoscopic coefficient. `ordinary` denotes Arthur's operator, `lower` the stable operator for the auxiliary group, already transported and evaluated on the image of the central element. Only finitely many terms contribute. The operator `stable` is the ordinary operator minus the sum of the weighted lower ones, as in (1). We take linear maps on the common symmetric algebra, using only their restrictions to the relevant centres. Thus central restriction to intermediate Levis uses the same symbol.

`Descent` records the following hypotheses on the integrals and transport to this chart.

* `Λ` is the ordinary sum over conjugacy classes in a stable class. `B` gives the individual weighted corrections in (2). `recursion` and `ordinaryEq` are (2) and (3).
* `lowerEq` is (4) after grouping by intermediate Levi and splitting the projected parameter into the identity and the other parameters as in (5)–(6). The terms `X` and `Y` include the inner weights. The outer operator weight is one in the identity fibre and is included in `term` in the other fibres. This step presupposes compatibility of the auxiliary equations, transfers, restriction of symbols and factorization of indices. The identity fibre at the top is empty, encoded by the vanishing of each `X` there.
* `principal` and `proper` give the two evaluations of (6) on p. 1004, using V.1.13 and the defining recursion at the bottom. The identity fibre has total $\Lambda_L^G-S_L^G$, while each proper fibre gives $\Lambda_L^G$.

`StableRadialStatement` asserts that the resulting linear operators solve the stable equations, with uniqueness on the centres. This is the algebraic deduction from those hypotheses. Constructing the chart, proving the transfer inputs and showing rational regularity of the transported operators are separate issues.
