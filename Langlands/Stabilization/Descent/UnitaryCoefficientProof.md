# The ordinary identity class in the unitary coefficient sums

`Langlands.Stabilization.Descent.unitaryCoefficient` proves
[`UnitaryCoefficientStatement`](UnitaryCoefficient.md) in the rational
[unitary chart](UnitaryChart.md) for $\mathrm{SU}(3,1)$. Write $O(r)$ for
`T.ordinary r`, $O_1=O(1)$ and $X=$ `T.parameter p`. The same distribution
$D.\mathrm{coeff}(O_1)$ occurs once in the global sum at $X$ and once in
the local sum at $D.\mathrm{atV}(O_1)$.

The two sums are those of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.1.9,
pp. 767–768 and VI.2.7, pp. 641–642. The map to ordinary classes is the
one in VII.8.4, pp. 919–920, here considered on transporters before
passing to double classes. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Computing the label

The [realization](UnitaryAction.md) at the prescribed change of basis $x$
includes a positive readout of the identity. This is the only part of the
realization needed in the proof. The matrix equation for $x$ need not be
used again. By [`J.compute`](ParameterClasses.md) the readout gives

$$
 J.\mathrm{chiDesc}([J.\mathrm{point}(1)]_{\mathrm{st}})
 = (B.\mathrm{pair}(p.\mathrm{val})).\mathrm{classOf}.
$$

For any rational semisimple $r$, `D.stableClass_eq` identifies the stable
class of $O(r)$ with the stable orbit of the transported point. `T.chi`
then expresses its label as the image of
$J.\mathrm{chiDesc}([J.\mathrm{point}(r)]_{\mathrm{st}})$ under the same
change of coordinates used in $X$. Both this change and `J.chiDesc` are
injective. By [`orbitClass_eq_iff`](ParameterClassesProof.md) and
`J.point_val`, `label_iff` thus gives

$$
 D.\mathrm{label}(O(r))=X \quad\Longleftrightarrow\quad
 1\text{ and }r\text{ are stably twisted conjugate}.
$$

Reflexivity gives the label of $O_1$.

## The fibres of the endpoint

For $y$ in `C.inclusion.Y` the condition on $y\sigma(y)^{-1}$ is precisely
the stable transporter condition at $1$. By
[`EllipticClasses.change_rep`](../TwistedElliptic/EllipticClassesProof.md)
every representative of its left coset has the same property. Applying
[`stableConjugacy`](../TwistedElliptic/StableConjugacyProof.md) to this
fixed coset gives a rational point $r$ with geometric image
$E(y)=y^{-1}\theta(y)$. The identity is quasi-semisimple by `C.ss`, so
[`EllipticTransport.quasiSemisimple`](../TwistedElliptic/EllipticTransport.md)
gives quasi-semisimplicity of $r$. Injectivity of `geometricPoint` for the
affine group makes $r$ unique. Consequently `mem_fibre_iff` identifies
membership in the fibre at $O$ with $O(r)=O$.

The transporter $y$ witnesses stable conjugacy, so this unique orbit has
label $X$. Conversely, every ordinary class has a representative in the
original chart since `J.point` and transport along `T.same` are bijective.
If the label is $X$, the stable conjugacy criterion supplies a transporter
with that representative as endpoint. This proves the nonempty-fibre
criterion for every ordinary class.

For $O_1$ one needs ordinary conjugacy. `globalOrbit_eq` uses equivalence
of rational twisted conjugacy to test equality of two orbits by membership.
Transport along `T.same` preserves this test by equality elimination. Thus
`ordinary_eq` says that $O(r)=O_1$ precisely when $r=g^{-1}\theta(g)$ for
some rational $g$. Taking geometric images and using injectivity again
identifies this condition with `C.returns y.val`.

## Finite support and removal of one class

Assume [`D.RationalLocalization`](ParameterLocalization.md). Choose a
representative of $D.\mathrm{atV}(O_1)$ and take its stable orbit at each
place in $V$, giving a tuple $Q$. The localization compatibility first
puts $X$ in `D.fibre Q` and then places every $D.\mathrm{atV}(O)$ for
$D.\mathrm{label}(O)=X$ among the rational classes in $Q$. There are
finitely many such local classes by `A.finite`. Over each of them the
coefficient has finite support by the first clause of rational localization.
The union of those supports bounds the support at $X$. This proves
`realized_sums`, since the sum itself defines `D.invariant X`.

For `SumsOn s d v` and $a\in s$, reinserting $a$ into $s\setminus\{a\}$
recovers $s$. The restricted support remains finite, so `finsum_mem_insert'`
gives $v=d(a)+\sum_{b\in s\setminus\{a\}}d(b)$ even if $d(a)=0$.
`split_term` applies this identity with $a=O_1$ to both sums. In the first,
the remaining classes are `T.others p`. In the second, they are all other
global classes with the same local rational class as $O_1$. No equality of
these two sets or numerical evaluation of the extracted distribution is
required.
