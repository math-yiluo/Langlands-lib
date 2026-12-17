# Split defect and root valuation labels under scalar extension

`defectLabels_iff` proves `DefectLabelsStatement` from
[UniformStrata](UniformStrata.md). For the same compatible generators
over the extension field, it converts between a geometric cameral lift
witnessing the defect and a root valuation stratum whose label occurs
over the ground field. The proof uses one inertia element throughout.
It only needs to produce a label, so it can work directly with a chosen
lift without classifying all labels on the arc.

## Descending nonemptiness

`rootStratum_nonempty_of_extension` works over any infinite field $k$
with a field map $\varphi:k\to K$. Let $\ell$ be the order of $w$ and
let $\zeta\in k$ be primitive of order $\ell$. An arc in the extended
stratum supplies a twisted Cartan series $y$ over $K$ with prescribed
root orders $m_i$.

For each root $\alpha_i$, the value $y_{m_i}(1\otimes\alpha_i)$ is
nonzero. By `Module.exists_dual_forall_apply_ne_zero` there is one
$k$-linear functional $f:K\to k$ nonzero on all these finitely many
values. Define the coefficients of a new series $z$ by extending the
additive forms
$$
x\longmapsto f\bigl(y_j(1\otimes x)\bigr)
$$
from the character lattice to $k\otimes_{\mathbb Z}X$. Linearity
preserves the lower vanishing conditions and the relation
$\varphi(\zeta)^j w y_j=y_j$ becomes $\zeta^j w z_j=z_j$.
Thus `descendCartan` obtains the same exact orders over $k$.

For a toral function $p$, `rotateToral` identifies the series obtained
by evaluating $wp$ on $z$ with the evaluation of $p$ followed by
$u\mapsto\zeta u$. The proof checks this on characters using the
contragredient Lie action. In particular each basic invariant of $F$
has zero coefficient in every degree $j$ with $\ell\nmid j$.
Reading off its coefficients in degrees $\ell r$ gives the desired
quotient coordinate in $t=u^\ell$. Equality on the basic invariants
extends to all invariants by the polynomial presentation. This
constructs a point of the ground-field stratum. The original arc over
$K$ need not descend.

## Computing the defect

Good characteristic passes to $K$ by equality of ring characteristics.
By `weylOrderUnit` and `Local.tameGenerator` we can choose an inertia
element $\sigma$ acting by $\varphi(\xi)$ at level $|W|$. At level
$\ell=\operatorname{ord}(w)$ the rotation is
$\varphi(\xi^{|W|/\ell})$, primitive since $\ell$ divides $|W|$.
Use `kummerSeries` with this rotation to embed the series in $u$ in the
geometric generic field.

For a free lift with monodromy $w$ at $\sigma$,
`Local.cameralMonodromyOfRegularArc` computes its conductor using the
fixed subspace of $w$. By `cartanAction` and `cartanExtension` this
is the rank defect $c_w$ in `defectLabels` over $k$. On the stratum,
`stratumDiscriminant` gives generic regularity and the identity
$\ell d=\sum_i m_i$, where $d$ is the discriminant order in $t$.
Cancelling $\ell>0$ yields
$$
2\delta+c_w=d
\quad\Longleftrightarrow\quad
\sum_i m_i=\ell(2\delta+c_w).
$$

Starting with `HasSplitDefect`, take $w$ from its lift. The theorem
`cameralSeries` supplies the twisted series and the finite root orders.
Injectivity of the Kummer embedding gives the stratum equation on
invariants. The descent argument and the displayed equivalence show
that the label belongs to `defectLabels`.

Conversely, embed the given twisted Cartan series in the geometric
generic field. The stratum equation makes this a lift of the specified
arc, and generic regularity gives it a free orbit. The rotation formula
for the embedding and `rotateToral` show that $\sigma$ acts on this
lift by precomposition with $w$ on functions. Uniqueness in the free
orbit identifies $w$ as its monodromy at $\sigma$. Applying the same
numerical equivalence gives the required witness of `HasSplitDefect`.
