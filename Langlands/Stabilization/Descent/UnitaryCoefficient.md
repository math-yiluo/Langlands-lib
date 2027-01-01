# The rational identity in the unitary class distribution

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.9, pp. 767–768 define the invariant distribution at a
realized parameter by adding the distributions of VI.2.3 over the
ordinary rational classes in its stable class. VII.8.4, pp. 919–920
uses the map from rational descent representatives to these ordinary
classes. `UnitaryCoefficientStatement` identifies the class of the
rational identity at both stages.

## Class and fibre

`UnitaryOrbit.Alignment` requires the input of `ParameterCoefficients`
to use the same twisted space and the same parameter coordinates as the
comparison of `ParameterClasses`. It requires agreement of the two
stable class maps on every rational semisimple point. The casts transport
points and classes along the indicated equalities. In particular
`ordinary` takes the global rational orbit of the actual point transported
by `ClassComparison.point`, which preserves its underlying rational value.
The input to `parameter` is the positive representative computed with
matrix $g$. Write $O_1$ for `ordinary` at the identity and $X$ for this
parameter in the coefficient family.

The label of $O_1$ is $X$ by the ordinary readout and the stable class
map. A transporter $y$ in the actual descent set at $1$ belongs to
`fibre` at $O$ when $y^{-1}\theta(y)$ is the geometric image of a rational
semisimple point of $O$. Each transporter gives a unique ordinary class.
The classes obtained in this way are exactly those labelled $X$, by the
stable transporter criterion and injectivity of the stable class map.
For $O_1$ the condition is precisely `Chart.returns`. Many transporters
can belong to this fibre. Its count modulo the double class relation is
a separate question.

## The two coefficient sums

For the summation conclusions the hypothesis `RationalLocalization` of
`ParameterLocalization` supplies finite support over each local rational
class and the relation of local and global labels. All classes labelled
$X$ project into the same local stable class as $O_1$. This class contains
only finitely many local rational classes by `Input.finite`. Hence the
global sum at $X$ has finite support, as recorded by `SumsOn`.

The first splitting extracts `D.coeff` at $O_1$ from `D.invariant` at $X$.
The second extracts the same distribution from `A.coeff` at the local
rational class `D.atV` of $O_1$. The two remaining index sets need not
coincide. Both splittings are equalities of distributions and remain valid
when the extracted distribution vanishes. The statement leaves its
numerical evaluation on a descended test to the formula of VI.2.3(7).
