# Simple factor in the Borel modulus

This module derives a decomposition used in comparing the inducing characters
for a simple reflection in Casselman (1980), *The unramified principal series
of p-adic groups I. The spherical function*, §3, pp. 397–399.

Given the simple retraction $ρ$ and compact representative $s$, write
$A=U\cap sUs^{-1}$ and $V=U\cap s\bar U s^{-1}$. The multiplication
$(a,v)\mapsto av^{-1}$ is a homeomorphism onto $U$, with inverse
$x\mapsto (xρ(x)^{-1},ρ(x)^{-1})$. The kernel description proves membership
in $A$. Unimodularity of $U$ then gives the product of the two conjugation
moduli by `closedRestrictCharacter_eq_mul_of_decomposition`.

Whenever the Weyl class squares to one, $s^2$ belongs to the Borel torus by
the rational centralizer calculation. Thus $s$ normalizes $A$. Conjugation
transports the restricted character of $A$ to itself, so this factor takes the
same value on $m$ and $s^{-1}ms$.
