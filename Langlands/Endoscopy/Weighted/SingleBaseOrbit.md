# Counting a single integral orbit on the base Levi

`LocalLieFamily.baseCount_of_single` gives a sufficient geometric criterion
for the integral count on the base Levi to equal the coefficient of one
rational class $c$. It isolates the counting step of the unit-discriminant
calculation in Halleck-Dubé, Lemma 16.17(1), pp. 155–156, used again in
Lemma 16.22, p. 160.

For general Lie sum data with compact open unit group $K$ and Lie lattice
$U$, `LieSumData.SingleOrbit` requires the following properties.

* There is an integral translate $g^{-1}\cdot x_c\in U$.
* Every class with an integral translate is $c$.
* $K$ acts transitively on the integral translates of $x_c$.
* At each such translate, every compact subgroup of its stabilizer is
  contained in $K$.

Assume also that $K$ preserves $U$. Write $H$ for the stabilizer of
$x_c$. Two integral translates give the same double coset in
$H\backslash G/K$ by transitivity. The chosen representative of that
coset still gives an integral translate by stability of $U$. For any
compact subgroup $T$ of $H$, its conjugate by $g^{-1}$ is a compact
subgroup of the stabilizer of the translate. Consequently $T$ lies in
$H\cap gKg^{-1}$, so the relative index in `LieSumData.cosetCount` is
one. Only this one summand survives in the extended nonnegative sum, and
all other classes contribute zero.

For a cell Levi, the pulled-back group of integral points preserves the
pulled-back lattice by equivariance of the Lie inclusion. The standard
measure condition supplies a compact $T$ for each class. The result
follows by summing the counts with arbitrary coefficients on the face
of `chartVector 0`. The criterion `SingleBaseOrbit` is a hypothesis here.
In particular the result does not assert transitivity or existence of an
integral translate from the discriminant alone.
