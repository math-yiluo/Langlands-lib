# Strict positivity on tori

Waldspurger, *À propos du lemme fondamental pondéré tordu*, p. 141, §4.4 p. 145 and
p. 172 after (21), uses topological nilpotence for semisimple Lie algebra
elements. Over a splitting field $E$ the torus variable is represented by the
additive map $x$ sending a geometric character to the value of its differential.
`Positive x` tests all such characters. With the multiplicative valuation of
Mathlib the test is $|x(χ)|<1$, including zero.

`ToralValuationStatement` is an auxiliary lattice calculation for the two
central projections in that passage. For a field with valuation and residue
characteristic $p$, every natural number prime to $p$ has value one. For a
pullback $f:X\to Y$ of character groups, `UnitCokernel p f` means the cokernel
is killed by a natural number prime to $p$. This holds if $p$ does not divide
the index of the image (an infinite index is represented by zero). Under this
condition positivity of $y:Y\to E$ is equivalent to positivity of $y\circ f$.
In particular, when $Y=Z\oplus D$ and
$x(χ)=z((fχ)_1)+d((fχ)_2)$ (`Splits`), positivity of $x$ is equivalent to
positivity on both factors. This is the differential of a product isogeny in
character coordinates. Determining the relevant cokernel exponents and
identifying the integral models are separate geometric steps.
