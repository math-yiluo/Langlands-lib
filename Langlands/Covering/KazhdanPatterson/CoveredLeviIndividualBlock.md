# Individual block actions in the covered determinant-power Levi

`twistedBlockInclusion` includes an individual twisted block cover in
the block cocycle by the single-block formula. Composing with the
supplied cochain comparison gives `coveredLeviBlockInclusion`. The
determinant-power central product restricts to that inclusion at a
tuple supported in one block.

The determinant-power subgroup of block \(i\) is the inverse image
of the linear matrices whose determinants are \(e\)-th powers.
Assume the coefficient group \(A\) has \(a^e = 1\) for every \(a\in A\).
An element of the block model with identity projection in block \(i\)
commutes with this subgroup. The two mixed cocycle values are one.
In the block cocycles, at least one argument is one in each coordinate.
The cross-block and total determinant terms use the bimultiplicative
pairing \(H\) with values in \(A\). The \(e\)-th power in the block
determinant and the exponent condition on \(A\) make these terms one.
For a general Levi element, take a lift of its \(i\)-th block and apply
the commutation result to the quotient by that lift.
`exists_conjugate_coveredLeviBlockInclusion` records the projection of
the chosen lift and its conjugation identity on the determinant-power
subgroup.

This uses Kaplan, Lapid and Zou, Representation Theory 27 (2023),
§4.1, (4.3a) and (4.3d), and the determinant-power central product of
§4.2. There \(A=\mu_n\), \(e=n\), and \(H\) is the Hilbert symbol.
[Journal article](https://doi.org/10.1090/ert/659)
