# Units over a good residue field

`Langlands.Ngo.Nonstandard.pairedUnits` proves
[`PairedUnitsStatement`](PairedCharacteristic.md) for any commutative algebra
$R$ over the field $k$. Write $p=\operatorname{char} k$. By `ringChar.spec`,
a natural number prime to $p$ has nonzero image in $k$. Its image is a unit
in $k$, and the algebra map takes this unit to a unit in $R$. The two
nondivisibilities in `GoodPrime` give this conclusion for the two indices
of the lattice intersection.

The same argument applies to $2$ unless $p\mid 2$. In that case $p\le 2$.
Since `GoodPrime` makes $p$ prime, the characteristic-zero alternative in
each `GoodCharacteristic` is excluded. For either datum the remaining
inequality $2h<p$ forces its `coxeterBound` $h$ to be zero.

Indeed, if $i$ were a root of height $a$, the opposite root would have
height $-a$ by `RootPairing.Base.height_reflectionPerm_self`. Both
$\max(0,a+1)$ and $\max(0,1-a)$ occur in the supremum defining $h$, so
$h\ge 1$. This contradiction proves that both root index types are empty
when $p\mid 2$.
