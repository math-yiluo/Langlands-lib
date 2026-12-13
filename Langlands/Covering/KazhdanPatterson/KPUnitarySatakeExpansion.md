# Unitary estimates for spherical Hecke tests

`KPUnitarySatakeParameter` means that the given eigenvalues occur as the spherical Hecke spectrum of a local automorphic object with a unitarizable action. This gives one way to verify the boundedness and conjugation conditions needed to separate spherical characters in `KPSatakeExpansion`. The estimate is the usual matrix coefficient bound applied to the spherical corner, as in the Hilbert space argument of `Langlands.Representation.Hecke.UnitaryCornerCharacter`. Here an invariant positive form suffices on the original smooth representation.

For any Satake character $\chi$ of such a parameter, `KPUnitarySatakeParameter.bound_star` proves

\[
  |\chi(f)|\leq \int |f(g)|\,dg,\qquad
  \chi(f^*)=\overline{\chi(f)}
\]

with the spherical Haar measure. Indeed, take a nonzero fixed vector $v$ and invariant positive form $b$. The corner acts by the given character by uniqueness of the Satake character. Pair this action with $v$ to obtain the integral of $f(g)b(v,\rho(g)v)$. Cauchy–Schwarz and invariance bound the absolute value of the coefficient by $|b(v,v)|$. Cancel this positive factor to get the estimate, which is independent of the representation. For the second assertion, unitarizability identifies the conjugate spectrum with the inverse spectrum. The resulting conjugate reciprocal symmetry gives the adjoint identity by `isSatakeCharacter_adjoint_iff`.

`KPSatakeExpansion.of_unitarizable` assumes the parameter and support identifications, unitarizable spherical realizations for all indices, and a comparison of convergent sums for every choice of Satake characters at those parameters. It chooses the characters from the spherical actions. The integral bound applies simultaneously to all indices at each place, and the adjoint realizes the conjugate values by one test. This constructs the required expansion. Establishing these realizations and comparing the sums in the covering problem are separate questions.
