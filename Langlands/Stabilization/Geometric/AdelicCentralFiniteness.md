# Central translates meeting a compact adelic set

`AdelicCentralFinitenessStatement` is a matrix criterion for bounding the
translation indices in James Arthur, *A stable trace formula III. Proof of
the main theorems* (`arthur-stable-trace-formula-III`), §2 pp. 15–18 and
§9 pp. 129–131. The need for a bound comes from extracting coefficients in
(9.3) and (9.4). The criterion is derived here.

## Statement

Let $F$ be a number field, $\iota$ a finite index set, and $Z$ a set of
pairwise commuting semisimple matrices in $M_\iota(F)$. Write $a_{\mathbb A}$
for the entrywise diagonal embedding of a rational matrix. For any compact
$K\subset M_\iota(\mathbb A_F)$, the following set is finite.
$$
 \{z\in Z \mid \exists g\in K,\quad
    g y_{\mathbb A}=y_{\mathbb A}g\ \text{for all }y\in Z,\quad
    g-z_{\mathbb A}\ \text{is nilpotent}\}.
$$
Semisimplicity is that of the associated $F$-linear operator. There is no
invertibility hypothesis on the matrices.

## Derivation

For $z,y\in Z$ and $k\ge 0$ consider $B=(z-y)^k$. The forms
$x\mapsto\operatorname{tr}(Bx)$ separate $Z$. Indeed, equality of their
values at $z$ and $y$ would force all positive power traces of $z-y$ to
vanish. After embedding $F$ in $\mathbb C$, the nilpotence criterion
`Langlands.RealReductive.isNilpotent_of_complex_power_traces` applies.
Nilpotence descends by injectivity. The difference is semisimple by
`Module.End.IsSemisimple.sub_of_commute`, so it must vanish. By finite
dimensionality, finitely many of the matrices $B$ span the same space and
their trace forms still separate $Z$.

For each of these $B$ and each witness $g$ for $z$, the product
$B_{\mathbb A}(g-z_{\mathbb A})$ is nilpotent since the factors commute.
Its trace vanishes, as can be checked at every place. Thus
$\operatorname{tr}(B_{\mathbb A}g)$ is the principal adele of
$\operatorname{tr}(Bz)$. The trace map on the left is continuous in $g$.
Its image of $K$ meets the closed discrete set of principal adeles in a
finite set by `Langlands.Global.principalAdelesDiscrete`. The finite tuple
of trace values therefore takes only finitely many values.

## Use with central data

Here $Z$ denotes a family of rational matrices. For the intended
application one takes the images of the translation indices in a faithful
representation of the group modulo the prescribed central subgroup.
For $g=z_{\mathbb A}u$ with $u$ unipotent and commuting with that family,
$g-z_{\mathbb A}=z_{\mathbb A}(u-1)$ is nilpotent. A single compact bound
for the support at the selected places and the allowed factors elsewhere
then works for every multiplier preserving that bound. This is the
uniformity needed in `CentralTranslateStatement`. Applying the criterion
requires establishing the representation, the compact bound and the
support condition for the distributions being used.
