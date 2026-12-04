# The height powers in the convergent cuspidal Weyl pairing

A whole-Levi Weyl term of the convergent constant term is itself
invariant along the target radical, so the target constant term fixes
it. Undoing the compact-picture normalization expresses the term as the
compact-picture operator times the height power of the transported
parameter. The height power is constant along the norm-one Levi
translate and can be taken outside the Levi test.

For a cuspidal inducing section and a cuspidal target test, the
resulting finite sum has one such height power and compact-picture Levi
pairing for each Weyl term. The terms are indexed once by each Weyl
class in `LeviMatchingWeylIndex`, from
`eisensteinCuspidalInducingWeylIndexedExpansion`. The statement
`EisensteinCuspidalWeylPairingHeightsStatement` therefore quantifies over
number fields in `Type`. The formula uses the actual adelic
intertwining integrals and the regular convergence region of the tested
constant-term expansion. This is the height separation needed before
integrating the split variable in the pairing of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §II.1, p. 645.
