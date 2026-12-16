# Good elements and power support in arbitrary Jordan type

For a number field $K$ containing a primitive $n$-th root of unity, $n>0$,
let $C$ be the data of the KP trace cover of rank $r>1$ with twist $c$.
Under `KPMezoAssumptionOne n r c`, `KPTraceCoverData.good_iff_pow` proves
that the rational lift of $g\in\mathrm{GL}_r(K)$ is good exactly when $g$
is an $n$-th power in $\mathrm{GL}_r(K)$. Here goodness means that every
lift of every element centralizing the projection commutes with the given
cover element. The result extends the regular support computation to all
rational conjugacy classes. It concerns the support of the geometric side
and makes no assertion about the values of orbital integrals.

`C.goodRationalClasses` is the image in the conjugacy quotient of the
matrices with good rational lift. Passing to representatives on both
sides gives `goodRationalClasses_eq_range`, identifying this set with
the range of `kpClassPower n`.

## Local support

In `KPCommutatorData.pow_of_good`, test the twisted commutator against the
scalar matrix of $b$. The formula relating it to the adjusted commutator
gives

$$H((\det g)^{r-1+2rc},b)=1$$

for all $b$. The field radical hypothesis and the full rank coprimality
imply that $\det g$ is an $n$-th power. Thus the determinant factor in
the commutator formula is trivial on the entire centralizer, and goodness
forces the adjusted commutator to be trivial there. The Artinian argument
`KPCommutatorData.general_root` gives the matrix root.

`kpLocalPower_of_good` verifies the field hypotheses for either convention
of the Hilbert pairing on a nonarchimedean local field of characteristic
zero. As in the regular support argument, the given kernel character
extends to the system in all ranks. Its field symbols are norm compatible,
so `KTheory.normCompatibleSteinbergRadical` propagates the Hilbert radical
criterion to the finite extensions.

## Rational classes

`KPTraceCoverData.charpolyPower_of_good` localizes goodness to the twisted
covers at each finite place. The local theorem supplies powers in the
completions. Transporting them between the two completion models allows
`kpCharpolyPower_of_eventually_pow` to produce a root in the rational
characteristic polynomial algebra.

Conversely, a rational power has such a polynomial root by
`kpCharpolyPower_iff_gl_pow`. Evaluation gives $x\in K[g]$ with $x^n=g$.
At each place, every matrix commuting with $g$ commutes with the same
polynomial in $g$. Hence the full adelic centralizer of $g$ centralizes
$x$. Its lifts commute with the rational lift of $x$ up to a central
kernel element killed by $n$. Taking the $n$-th power therefore gives
goodness of the rational lift of $g$, as proved by
`KPTraceCoverData.good_of_charpolyPower`.
