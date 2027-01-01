# A common level for all proper sections

This consequence of [finite presentations](FinitePresentations.md) and
[section sampling](ProperSectionSamples.md) concerns the local intertwining
relations of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3, §1.10, pp. 29–31](https://arxiv.org/abs/2410.13504v3).
Fix a target key $x$, a reference presentation $p$ and an operator system
$R$. Assume `SemisimpleParameters` for the extension, `Presents` throughout
the table and the action laws for each positive presentation of $x$.

`common_section_checks` finds a compact open subgroup $L$ inside any
prescribed open subgroup and inside the identity component. For **every**
compact open $V\leq L$ there is a finite set $S$ of points with

$$
  |S|\leq \#(B.\mathrm{Presentation}(x))\cdot
             \#((B.P(x)).\mathrm{family}.\mathrm{Full}).
$$

For $S$ or any finite superset, `SectionChecks` at $V$ is equivalent to
`SectionLevels` for $p$. The checks use the same tests for every positive
presentation $q$.

* Evaluate the kernel defect of $q$ on the mass-one indicator of $V$.
  It must vanish.
* For each $a$ in the point set and each full component class, compare
  the section values of $p,q$ on the characteristic function of $aV$
  whenever it satisfies the support condition of the chosen lift in $q$.

The set $S$ may depend on $V$, the reference and the operators. The bound
counts representatives. A test may require evaluating several words.

For the proof, induct over the finite set of presentations. At each step
shrink first for side zero and then for side one using the persistence
of the coset basis existence theorem under further shrinking. At any
permitted $V$, take the union of the point sets from the spanning
selections. The cardinal bound follows by summing their individual bounds.
If `SectionChecks` holds on a superset, each selected column vanishes on
the allowed coordinates by the support of its coset. The indicator check
and the selection criterion now give the full level tests for each
positive presentation. Conversely `SectionLevels` gives descent and
supported agreement for each of them, hence the checks at any level and
on any set of points. This result addresses the section comparisons.
The transfer tests in the [proper packet criterion](ProperCriterion.md)
remain separate.
