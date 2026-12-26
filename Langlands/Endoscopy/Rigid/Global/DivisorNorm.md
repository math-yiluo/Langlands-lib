# Torsion classes and the norm on divisors

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.7, Lemma 3.7.6 (p. 48), identifies the torsion in the
finite level cocharacter quotient with classes represented by norm-zero
divisors. `Index.divisorNorm` sums simultaneous translates of the positions
and the coefficients, using one lift of each element of the finite Galois
quotient. When the quotient acts on the coefficients, `Splits.translate_eq`
shows that the lifts have no effect. Right multiplication permutes the
indices in the sum, so translating the divisor leaves its norm unchanged.

Consequently the norm kills each elementary difference and hence the
relations. If a nonzero integer multiple of the divisor represents zero,
the same integer kills the norm. For torsion-free coefficients this gives
zero norm by checking each coefficient. This is `Splits.norm_zero_of_torsion`.

For the converse assume that the larger coefficient group modulo the
smaller one is torsion. Given a divisor $f$ of degree zero, finite support
gives a common nonzero multiplier $m$ with $mf$ in the smaller group.
Every translate of $mf$ differs from $mf$ by an augmentation relation.
Summing and using $Nf=0$ shows that $|\Gamma_{E/F}|m$ kills the class of
$f$. This proves `Index.torsion_of_norm_zero` directly without a finiteness
theorem for cohomology.

For a valid torus pair, geometric surjectivity and the rational lifting
lemma for split tori put a nonzero multiple of every cocharacter of the
quotient in the image of the source lattice. Its target lattice is
torsion-free. Thus `torus_torsion_iff_norm` gives the equivalence for all
numerator divisors at a splitting level, including the chosen support
condition. The calculation works with the relations of `PlaceDivisors`.
At admissible levels `Index.relations_eq` identifies them with the ordinary
augmentation of degree-zero divisors in the smaller lattice.
