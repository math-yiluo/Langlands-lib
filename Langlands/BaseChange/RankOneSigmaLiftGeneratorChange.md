# Changing the generator of a rank-one σ-lift

The module proves `Langlands.BaseChange.rankOneSigmaLift_changeGenerator` for
rank-one representations over a cyclic extension. The upper field is a
characteristic-zero nonarchimedean local field with the relative module
topology. If the admissible upper action is irreducible, a lift for one
generator is a lift for any other generator, with the same underlying linear
intertwiner and the same constant.

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter I, §6.2(c), printed p. 51, gives generator
independence in the tempered setting. The rank-one argument here uses the
concordance and associated measures of Henniart–Lemaire, *Changement de base et
induction automorphe pour GL_n en caractéristique non nulle* (2011),
I.2.4–I.2.5, printed pp. 14–18, and their distributional lift definition in
II.2.7, printed p. 67.

The norm relation in rank one comes from the field norm on determinants.
The twisted centralizer for either generator is the embedded base
multiplicative group. Conjugation on it is trivial, so associated measures
have the same criterion on this common subgroup.

Hilbert 90 identifies the image of each coboundary with the norm-one group.
The two coboundaries descend continuously to the same compact left quotient.
To compare orbital integrals, integrate the test function of the product of
the two coboundaries, multiplied by the orbit representative, over two copies
of that quotient. Each inner integral is unchanged by the other coboundary
because it is realized by a right translation of the quotient. Fubini equates
the two orbital integrals after cancellation of the positive finite quotient
mass. This gives the required implication between the two concordance
relations with the original measures.

The irreducible admissible upper action has a scalar character model, so the
original intertwiner commutes with every group action and forces invariance
under its generator. The common coboundary image then gives invariance under
the second generator. The original linear equivalence supplies the new
intertwiner, and the concordance comparison gives the same distributional
identity.
