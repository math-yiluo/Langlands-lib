# Simultaneous singleton classes in a regular power fibre

`KPTupleRootClasses n k a` records $k$ conjugators and diagonal coordinates for
each solution of $t^n=a$. The diagonals form a complete system of singleton
Levi classes for $t$ and their powers form one for $a$. By `pow_eq` the
coordinatewise powers are independent of the choice of root.

For regular semisimple $a$, `exists_kpTupleRootClasses` chooses a class system
for $a$ and pulls it back to every root using `InducedLift.fibreEquiv` and
`InducedLift.root_classes`. Determinants identify each rank-one block with its
scalar. This specializes the blockwise induction geometry to the torus.

`KPTupleRootClasses.card` assumes positive $n$, a primitive $n$-th root of
unity in the field, one root of $a$ and one class index. Dividing diagonal
coordinates by those of the chosen root gives a bijection from the fibre to
$\mu_n^r$. Its inverse multiplies each coordinate by the chosen root of unity
and conjugates back. Thus the fibre has $n^r$ elements. The class index
hypothesis is essential to this argument and is absent on the nonsplit locus.
