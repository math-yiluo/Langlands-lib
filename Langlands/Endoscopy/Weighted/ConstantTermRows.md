# Localization of induced distributions under translation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1, pp. 119–120, defines induction of geometric distributions by duality
with the constant term. The equisingular comparison of II.1.2, pp. 185–186,
and the induction in II.1.7, pp. 199–203, motivate the local family needed
for `UnitSpecialization`. The row criterion and the compact support argument
below are internal.

## Constant terms in fixed Haar frames

`Unramified.ConstantTermRows p q` uses tests $A$ for the Levi and $B$ for
the ambient group. Its linear map $N$ sends raw $B$ tests to raw $A$ tests
with the normalization for the given Haar frames. It includes a dense set
of comparison indices in $A$ and a finite row in $B$ for each. The orbital
evaluation of $Nf$ at such an index equals this row applied to $f$. The
Levi evaluations are continuous in the index on the whole Levi parameter
space. The label $p$ there is continuous. On the support of a row, each
ambient label $q$ equals the image of the Levi label under a fixed continuous
map $d$ of class spaces. `Matching` encodes the finite rows. No endoscopic
transfer identity is required to specify them.

A test annihilated by every $B$ evaluation has zero rows. Its constant term
has zero evaluations on the dense set and hence everywhere. This gives
`onTests` on the quotients. `induce` is its transpose and `apply_class`
identifies its evaluation on the class of any raw test. `localize` shows
that the local dual at $c$ maps to the local dual at $d(c)$. Indeed, an
ambient test vanishing near $d(c)$ pulls back to one vanishing on the
comparison locus near $c$ by the support condition. Local detection extends
this vanishing to the whole germ by continuity.

`transitive` and `commute` reduce induction in stages and compatibility with
translation to equalities of orbital evaluations on dense sets. In each case
`eq_dense` gives equality of classes, so transposition proves the identity
on distributions. These results assume the indicated equalities on raw tests.

## A family of slices

Consider a continuous parameter map $z$ to the group acting on the twisted
space. Assume the index translations cover the jointly continuous motion
$\sigma_b$ of classes and that the test translations act by pullback along
left multiplication by $z(b)$ in an injective chart of compactly supported
locally constant functions.

`eventually_left_eq` proves uniform invariance under sufficiently small
translations. On the compact support this follows by compactness and joint
continuity of the action. Intersect the resulting neighborhood with its
inverse to handle points carried into the support. The test is zero at both
points in the remaining case. Applying this to the relative translation
$z(b)z(x)^{-1}$ and a representative of the constant term gives testwise
local constancy of the induced family at $x$.

For $\gamma$ in the local dual at $c$, `sliced` obtains `SlicedFamily` for
$b\mapsto N^*(a_b\gamma)$ at $x$. The moving class is $d(\sigma_b(c))$ by
`OrbitalTranslation.onDist_local` and `localize`. The ambient class space is
assumed locally compact, Hausdorff and totally disconnected. The requisite
`LeviSlices.OrbitData` at $d(\sigma_x(c))$ gives `AtClass` by
`LeviSlices.atClass_of_orbitData`. The constant term rows, the translation
chart and the orbit data are inputs to this construction.
