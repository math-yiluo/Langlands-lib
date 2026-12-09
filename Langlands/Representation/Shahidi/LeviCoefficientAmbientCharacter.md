# Ambient characters and Levi local coefficients

`sectionTimesCharacter` multiplies each section value by a character of the
ambient group. When the character is trivial on the two matrix radicals,
the source Jacquet integral gains the character of the Weyl representative.
The weak intertwining integral gains that scalar as well as the character
of its argument. In the swapped Jacquet integral the argument is an inverse
Weyl representative times a radical element, so the two character scalars
cancel there.

`SatisfiesLeviLocalCoefficientEquation.multiplySectionByCharacter` applies
these calculations to a single section and multiplies its coefficient by
the Weyl scalar. `IsLeviLocalCoefficient.multiplySectionByCharacter` gives
the rational formula for the image of every source function set under
pointwise multiplication by the character. It uses the same Levi
representation for the weak integral. The character computations use the
coordinates of Shahidi, *Fourier transforms of intertwining operators and
Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), p. 72,
(0.1)–(0.3).
