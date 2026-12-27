# Ambient support from the regular weighted rows

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a),
pp. 29–30, (3.1), uses the regular weighted defect. The proof of
Lemma 4.3 in §4, pp. 56–57, uses its local expansion up to compact
support. See also Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VIII.4.4, pp. 975–978. The central
integrals of VIII.2.2, pp. 957–958, motivate the compactness on
central height cosets below. A related multiplier identity for theta
appears in VIII.1.6 (3), p. 948.

Let $D$ be the ambient height chart and $O$ the Levi orbital chart.
Suppose `Realizes` holds for the endoscopic minus ordinary defect
$I^E-I$ on the comparison locus $V$, with realized class $\epsilon f$
and comparison map $\theta$. Let $r$ take Levi heights to ambient
heights. For each $i\in V$, assume the weighted difference at $i$
is unchanged by cutting the input test to height $r(h_i)$, where
$h_i$ is the height of $i$. This is the cutoff part of
`IsWeightedSlice`.

`projectedSupport` is the image under $i\mapsto r(h_i)$ of the
indices where a class has nonzero regular orbital value.
`projectedSupport_epsilon` gives the inclusion
$$
  \operatorname{projectedSupport}_r(\epsilon f)
  \subseteq D.\mathrm{height}(\operatorname{supp} g)
$$
for **every** compact test $g$ representing the input class $f$.
Here the support is the set of nonzero values.

To see why the conclusion holds at all indices, first fix a Levi
height $l$. If a class vanishes on the indices in $V$ of height $l$,
its compact component at $l$, included back in the almost compact
quotient, vanishes on all of $V$ by `eval_component`. It therefore
realizes the regular values of the zero input. Uniqueness at zero
and injectivity of compact inclusion prove that this component
vanishes. This is `component_zero_of_regular`. Now if $r(l)$ is
outside the displayed image, the corresponding cutoff of $g$ is
zero. The row assumption and the realization identity give the
vanishing required for the component argument. Evaluating at an
arbitrary index of height $l$ proves the inclusion.

For a `CentralHeightProjection` with projection $r$, the height
image of the support of $g$ is finite by compactness and local
constancy. `CentralHeightProjection.mem_cosetClasses` then yields
`epsilon_coset_of_slice`. Thus one almost compact representative
agrees separately on each central height coset with a compact test.
Subtracting the compact correction in `Realizes` proves the same
assertion for $\theta f$ in `theta_coset_of_slice`.

Finally `epsilon_schwartz_iff_theta` uses only the compact correction.
Compact classes have rapidly decreasing coefficients for every family
of forms, and the classes satisfying the coefficient bounds form a
submodule. Hence the Schwartz condition is equivalent for the two
classes. Establishing decay for either class requires further input.
