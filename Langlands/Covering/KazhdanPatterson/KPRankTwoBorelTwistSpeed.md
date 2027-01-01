# Common twist speed of the determinant types

`borelTwistSpeed` treats a nonzero Borel inducing vector of determinant type with prescribed outside parameters for each twist. Fix one outside place and put $r_i$ equal to the pairing of the relative coordinate at $1$ with the character logarithm on the diagonal uniformizer in slot $i$. The speed $s=(r_0-r_1)/4$ depends only on this place and coordinate.

The imaginary twist never annihilates the vector. Uniqueness of the outside type and the explicit local characters of the inducing character therefore give the two roots as the untwisted values times $\exp(i t r_i)$. The untwisted values coincide by `BorelDeterminantType.equal_roots`. Thus if $x=\exp(2 i s t)$ and $y=\exp(-2 i s t)$, the roots $a,b$ satisfy $ay=bx$ and $xy=1$. Squaring $ay(x-y)=a-b$ and using $(ay)^2=ab$ gives $(a+b)^2/(ab)-4=(x-y)^2$.
