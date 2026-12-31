# Matching points with integral Jordan torsion

The surviving twists in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–154, are selected by an integral condition on the torsion part. `IntegralJordanMatch R j` asks for a point in the matching locus of the row $j$ with a twisted Jordan decomposition whose prime-to-residue-characteristic part lies in the ambient hyperspecial coset. It uses the ambient group realization of the compact origin $R$. The topologically unipotent factor can lie outside the level.

`CommonTwists.integralJordanMatch` selects a surviving twist using the enumeration in an integral matching. The smaller Lie class set contains the rational orbit of the given base vector. Their pair gives the matching point, and the associated integral row supplies both the decomposition and the unit test.

`survivor_of_jordan` works in the reverse direction for a frame at such a point. Uniqueness of the twisted Jordan decomposition identifies the ambient image of the residual point of the frame with the given torsion factor. `geometric_unit` uses the intersection of the ambient level with the Levi, writing the residual point as a rational translate of their common origin. This shows that the base of the residual twist belongs to its own twisted unit.

Finally `survivor_of_integral_base` represents the identity double class by $1=g t_i a$ with $g$ rational and $a$ in the isotropy subgroup. Conjugation by $g t_i=a^{-1}$ fixes the base point, proving that $i$ survives. This construction needs no support test on the product of the two Jordan factors.
