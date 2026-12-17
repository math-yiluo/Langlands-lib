# Section labels for arrows between quotient torsors

`Langlands.Ngo.Counting.Realization.labels` reduces the arrow classification
in `TorsorRealizationStatement` to uniqueness and existence for matching
sections. Fix geometric sections $x$ of $A$ and $y$ of $B$. Write $p(s)$
for `sectionPoint` and $z_s(g)$ for `sectionTwist`, so that
$z_s(g)\cdot g(s)=s$. The hypothesis `h` says that every section $y'$ of
$B$ with the same point and twist as $x$ is the image of $x$ under a
unique arrow $A\to B$.

The formulas follow from the torsor action. An arrow $f$ preserves the point
by commutativity with the maps to the acted-on scheme. Naturality and
equivariance give $z_x(g)\cdot g(f(x))=f(x)$, so uniqueness of the torsor
difference gives $z_{f(x)}(g)=z_x(g)$. For a geometric group point $t$,
equivariance gives $p(t\cdot s)=t\cdot p(s)$. The corresponding twist is
$$
z_{t\cdot s}(g)=t\,z_s(g)\,g(t)^{-1},
$$
since the right side acts on $g(t)\cdot g(s)$ to give $t\cdot s$.

By definition, `sectionLabel` is the unique $t$ with $t\cdot f(x)=y$.
Applying both formulas at $s=f(x)$ shows that the label transports the
point and twist as required. Equal labels imply equal images of $x$ after
acting by the inverse label. Uniqueness in `h` then gives equal arrows.
Conversely, given a label $t$ satisfying the two transport equations, take
$y'=t^{-1}\cdot y$. The formulas give $p(y')=p(x)$ and $z_{y'}=z_x$
pointwise. Existence in `h` produces an arrow sending $x$ to $y'$, and its
label is $t$ because $t\cdot y'=y$. Packaging this bijection as an
equivalence keeps its forward map definitionally equal to the section label
after projection.
