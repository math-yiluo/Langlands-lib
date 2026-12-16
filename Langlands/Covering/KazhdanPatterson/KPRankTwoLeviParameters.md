# The local characters along the relative parameter line

`leviPlaceCharacters` restricts a character of the adelic Levi, multiplied
by the parameter character, to the two local multiplicative groups at a
finite place. Each restriction inserts a local unit in one diagonal
coordinate and one everywhere else. Multiplying the two values on the
diagonal entries recovers the twisted character on their pair of idèles.
By the local and global half-modulus formulas, `leviPlaceCharacters_multiplier`
then gives the normalized local Borel multiplier for any complex parameter.

Suppose the initial character is unitary. Fix a real linear coordinate
on the relative parameter space and let $c$ be the coordinate of the
centered first block parameter. Write $L$ for the logarithmic norm of
the local uniformizer. Evaluation of the centered parameter on the two
uniformizer axes gives $L/2$ and $-L/2$. Since $L<0$, the parameter is
nonzero, so $c\ne 0$. Every real parameter with coordinate $t$ is
$t/c$ times the centered one. The corresponding imaginary twists of
the two uniformizer values therefore have frequencies $L/(2c)$ and
$-L/(2c)$. `unitaryLine_leviPlaceCharacters` applies the criterion for a
unitary line of opposite twists. No unramifiedness hypothesis enters.
