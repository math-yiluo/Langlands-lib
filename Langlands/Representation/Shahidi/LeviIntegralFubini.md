# Fubini for integrable Levi-stabilized Jacquet integrands

`leviStableIntegral_eq_integral` chooses an increasing exhaustion of the
matrix space by compact open additive subgroups above the given
stabilizing threshold. Each subgroup is invariant under the compact open
subgroup of Levi unipotents in the stabilization hypothesis. The integrals
over the exhaustion are constant, and integrability identifies their
limit with the ordinary integral.

`iterated_leviStableIntegral_eq_integral` applies this result to almost
every inner slice of a jointly integrable function. Fubini gives an
integrable function of the outer variable that agrees almost everywhere
with the stabilized inner values. The same exhaustion argument then
identifies the stabilized outer value with the joint integral.

`threeBlockJacquet_leviStableIntegral_eq` compares the two bracketings
by the product Haar measure change of variables, using an interchange of the
two right-associated coordinates to put the outer coordinate first. This
is a derived integration result for the Levi-stabilized version of the
open-cell formula in Shahidi, *Fourier transforms of intertwining
operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984),
p. 72, (0.2).
