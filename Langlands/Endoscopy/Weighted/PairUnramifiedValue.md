# Uniformizer cocycles for unramified tori

This is a local calculation for the nonsquare case of Halleck-Dubé,
Lemma 16.21, pp. 159–160. Work with a torus $T$ over a nonarchimedean
local field $F$. `InertiaFixesCharacters` means that separable inertia is
in the kernel of the Galois action on its geometric character lattice.

Under that hypothesis, `splitting` obtains a finite Galois unramified
splitting field $E$ by taking the fixed field of that kernel. The kernel
is open since it contains the subgroup fixing any finite Galois splitting
field. For a geometric cocharacter $x$, `value` gives an unramified point
whose geometric image is $x(\varpi_F)$. Its Kottwitz image is represented
by some $y$ having the same class as $x$ in **full** coinvariants. To see
this, lift $x$ to $E$ and apply `ArithmeticComparison.frobenius_value` with
the coefficient $\varpi_F$ at the identity and $1$ elsewhere. Inertia
restricts trivially to $E$, and the product of the coefficients is
$\varpi_F$. The character formula `geometricValue_permutationPoint'`
identifies the point.

Suppose further that inertia fixes $x$ and a chosen arithmetic Frobenius
lift $\varphi$ sends it to $-x$. Evaluation at the ground field uniformizer
commutes with Galois action and takes negation to inversion. Thus the point
is fixed by inertia and its product with its Frobenius translate is $1$.
`cocycle` applies `cyclicCocycle` with period two, obtaining a locally
constant cocycle trivial on inertia and taking $\varphi$ to $x(\varpi_F)$.
The arithmetic class formula `ArithmeticComparison.arithmeticTorusClass`
with trivializing element $1$ sends its class to the class of $x$ for
every cup-normalized torus class map.
