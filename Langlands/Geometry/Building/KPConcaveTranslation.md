# Apartment translation to nonnegative ordinary depths

`exists_nonnegative_concave_shift` gives a real cocharacter \(v\) with
\(g(a)+a(v)\ge 0\) at each relative root and at zero. Concavity at zero
first gives \(g(0)\ge 0\). For any zero-sum list of roots and zero, the cost
given by the sum of its depths is nonnegative. To see this, remove a zero
entry when present. For a nonzero first entry \(a\), pairing the sum with
its coroot gives another entry \(b\) with negative pairing. Then \(a+b\)
is a root or zero. Replacing the two entries by their sum reduces the
length and weakly decreases the cost by concavity.

The split torus identifies the characters with integral coordinate vectors.
The list argument applies to every nonnegative integer relation by
repeating each vector with its multiplicity. A strictly positive real
relation with negative cost would also give one over the rationals. The
proof increases the cost entries to rational numbers while keeping their
weighted sum negative, then rationalizes the coefficient functional while
retaining its vanishing on the coordinate rows and its strict inequalities
on the coordinate basis and the negated cost vector. Clearing denominators
would yield a nonnegative integer relation of negative cost.

The supporting functional for the cone on \((a,g(a))\) and \((0,1)\)
is nonnegative on these generators and positive on at least one of them.
It is positive on \((0,1)\), since otherwise the inequalities on opposite
roots force it to vanish on all generators. Dividing its horizontal
coefficients by this positive value gives the required real cocharacter.
`exists_nonnegative_ordinary_depthMoyPrasad_eq` translates the point by the
image of \(v\) in the apartment translation space and increases the depths
by \(a(v)\). The root-filtration translation formula and the zero shift
of the torus depth identify all the filtration terms.

The translation is the one in Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Fact 7.3.8 and Lemmas 7.3.9 and 6.1.6, printed pp. 248
and 200 (PDF pp. 279 and 231). The argument uses supporting functionals on
the augmented finite set of root coordinates and depths.
