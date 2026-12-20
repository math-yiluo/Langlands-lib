# From pure simple constituents to geometric splitting

Let $X$ be separated of finite type over a finite field of characteristic
different from ℓ. Fix an embedding $\iota$ of the coefficient field into
$\mathbf C$. `OnSimpleSubquotients P K` tests $P$ on every simple object
which is a quotient of some subobject of $K$. For a middle perverse sheaf,
`PureConstituents` requires arithmetic purity of each such simple object at
some real weight, which may depend on the object.

`PureConstituentsStatement` gives an `ArithmeticWeightFiltration` in degree
zero for every perverse sheaf satisfying this condition. In particular,
if all perverse cohomology sheaves of a complex $K$ satisfy the condition,
they all have these filtrations. If also $K$ is arithmetically pure of
weight $w$, its perverse cohomology in degree $i$ is pure of weight $w+i$.
Over the algebraic closure the connecting maps in `VanishingSteps` vanish.
For each interval $[a,b]$ bounding the perverse amplitude the geometric
pullback is isomorphic to the direct sum of its shifted perverse cohomology
objects indexed by that interval. The statement gives no arithmetic splitting.

This criterion combines the finite length argument of Beilinson, Bernstein
and Deligne, *Faisceaux pervers* (1982), 4.3.1(i), pp. 112–113, with the
weight filtration and truncation arguments of 5.3.5–6, pp. 136–137, and
5.4.1, 5.4.4, pp. 141–142. It isolates the implication using `GradedPure`
and `GeometricSplittingStatement`. The hypothesis on simple constituents
remains explicit even when $K$ is pure.
