# The mixed grade in Artin conventions

Use a common algebraic closure. Write $W$ for the base Weil subgroup and
$S$ for the Weil subgroup of $E$ inside $W$. The Deligne group is
$D=\mathrm{SL}_2(\mathbf C)$. For parameters $X,Y$ over $E$ of dimensions
$m,n$, the rectangular space carries $X\otimes Y^\vee$. The space
`Tower.sections` induces this from the preimage of $S$ in $W\times D$.
This works for equal fields and for quadratic extensions, and the
calculation in fact allows every finite extension in the common closure.

## From sections to the geometric pair

Let $a(w)$ be the diagonal of the geometric norm $\nu$. `evaluateEquiv`
takes a section $f$ to the function

$$
 w\longmapsto \operatorname{flatten}(f(w,a(w))).
$$

Equivariance of the rectangular action gives covariance under $S$. The
graph of $a$ meets every coset because $D$ lies in the inducing subgroup.
Thus evaluation is injective. The two subgroup indices agree, so the
induction rank formula proves bijectivity. Right translation by
$(w,a(w))$ becomes the Weil action of `geometric` by `evaluate_weil`.

For the upper unipotent $u(z)$ in $D$ one has
$a(w)u(z)=u(\nu(w)z)a(w)$. Applying covariance and differentiating the
matrix entries at zero proves `evaluate_monodromy`. In particular, the
induced operator at $w$ acts by $\nu(w)$ times the original monodromy,
which in rectangular coordinates is $P\mapsto N_XP-PN_Y$ by
`ReflectionMixed`.

## Artin convention and the grade

`grade` is the weight-one `GradedPair` for `mixedL X Y`. `dimension`
gives $mn$ before induction, the exponent in the change of field for this
factor. `inducedGrade` uses `GradedPair.induced`. The local factor
convention takes the dual of the geometric pair. `artinEquiv` applies
`PairInduction.dualInduction` to identify induction of that dual with
the dual of `geometric`, respecting monodromy. This change of Frobenius
convention is additional to the dual in the definition of the reflection
quotient.

`associatedGrade` inserts `associatedArtinRep` in the GL block and allows
any residual L-parameter. If both parameters come from Arthur parameters,
`associated_action` evaluates both Arthur factors at the same Artin norm
diagonal, retaining the full Deligne variable. Thus both kinds of residual
input use the preceding derivative calculation.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 25–26, §2.2 pp. 39–40 and §6.5.1 Step 3. The graph evaluation
and its derivative are a comparison with the Library's common-closure
Weil–Deligne realization of these parameters.
