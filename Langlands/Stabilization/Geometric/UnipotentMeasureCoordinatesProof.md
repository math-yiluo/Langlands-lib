# Proof of the coordinate criterion for orbital measures

`unipotentMeasureCoordinates` proves
`UnipotentMeasureCoordinatesStatement`, with the notation of its statement
page: $O_b$ is the orbital integral of $b$, $q_b$ its ratio to the basis
distribution and $A_p$ the basis of $U_p$.

The proof first places each integral in the same subspace of the test
dual. The membership criterion `mem_Γunip_iff_part`
and uniqueness of the part containing an identity class from
`Descent.UnipotentCoordinates` put the orbital label of $b$ in the given
part $p$. Write it as $(p,i)$. The vector $q_b A_p(i)$ then evaluates
to $O_b$ by the ratio identity. Its coordinate function is supported at
$i$ with value $q_b$, exactly the function `coord` on this part.

Take the finite sum of these vectors weighted by $a_b$. Linearity gives
its evaluation on every test and its coordinate at every $j$. Equality
with $d$ as elements of the test dual follows from pointwise equality by
extensionality. Equality of all coordinates gives the same vector identity
by injectivity of the coordinate map.

For the second equivalence apply the first to `ellipticVector`, whose
coordinates are the elliptic coefficients by definition. Uniqueness of
the identity part replaces the indices $(p,j)$ by all unipotent indices.
