# Quadratic splitting of Brauer two-torsion over a cubic extension

`exists_totallyComplex_quadratic_disjoint_splitting_cubic` takes a cubic extension of a number field and a central simple algebra over the cubic field whose Brauer class is killed by two. It gives a totally imaginary quadratic extension of the original number field, linearly disjoint from a specified finite subextension, such that the central simple algebra splits over the compositum with the cubic field.

The proof collects the finite places where the algebra remains nonsplit and the corresponding places of the ground field. At each such ground-field place, the radicand is chosen to remain nonsquare in every completion of the cubic field above it. Weak approximation makes the quadratic extension totally imaginary and disjoint from the specified extension. At each nonsplit finite place the compositum contains the square root of a nonsquare in the completed cubic field, so the completed degree is even. The even-degree Brauer splitting theorem gives local splitting there. Complex completions also split the algebra. The Brauer locality theorem gives splitting over the compositum.

This implements the quadratic splitting step of Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), Proposition 6.14 and Lemma 6.29, printed pp. 332–334 and 373–374.
