# Spherical vectors and torus stabilizers in a split integral model

`CoverSphericalModel v m E C` describes a group \(E\) over \(\mathrm{GL}_{m+1}(F)\) for a
discretely valued field \(F\) with uniformizer \(\varpi\). Its data include a central
homomorphism \(\zeta \colon C \to E\) with scalar projection and image containing the
projection kernel, a character \(\chi \colon C \to \mathbb C^\times\), and a
splitting \(\kappa\) of the integral subgroup. The upper and lower unipotent splittings
agree with \(\kappa\) on their integral parts. The lattice homomorphism \(t\) lifts
\(b \mapsto \operatorname{diag}(\varpi^{n b_i})\) for \(n>0\). Its value on the
constant exponent \(1\) is \(\zeta(t_C)\). The model also requires compatibility
with integral diagonal and permutation matrices, and a dichotomy for diagonal lifts.
A diagonal lift factors through \(t\), \(\zeta\), and the integral splitting, or
conjugation by an integral diagonal lift multiplies it by a central element whose
character value differs from \(1\).

## Consistency on the double coset

`t_inv_mul_κ_mul_t_of_antitone` compares conjugation before and after splitting.
For an antitone projected exponent and an integral matrix \(k\) whose conjugate by
the inverse projected torus element is integral, both procedures give the same lift.
The two homomorphisms from the intersection subgroup agree on its lower unipotent,
diagonal, and upper unipotent generators by
`Langlands.GeneralLinear.TorusConjugateIntegral.conjIntegral_le`.

`χ_eq_one_of_t_conj` shows that if \(t(b)^{-1}\kappa(k)t(b)=\zeta(c)\kappa(k')\)
for integral \(k,k'\), then \(\chi(c)=1\). After projection, determinants show
that the scalar in the projection of \(\zeta(c)\) has valuation \(1\), so the
conjugated matrix remains integral. The agreement of the two splittings puts
\(\zeta(c)\) in the image of \(\kappa\), where the model assumes the character
is trivial. Conjugation by a lifted permutation reduces the general case to
an antitone exponent.

## Construction and uniqueness of the vector

`sphericalVector` assigns \(\chi(c)\omega(b)\) to the Iwasawa form
\(n_U(x)t(b)\zeta(c)\kappa(k)\) and vanishes on the complement. The lattice character
\(\omega\) includes any half-modulus factor used in the normalized principal series.
In `value_eq`, uniqueness of the projected Iwasawa exponent shows that two forms
differ in the lattice argument by a constant exponent. The condition
\(\omega(1,\ldots,1)=\chi(t_C)\) transfers that difference to the central factor.
The remaining ambiguity is in the image of the integral splitting.

`isSemiSpherical_sphericalVector` proves the left upper-unipotent, left integral
diagonal, central, and right integral transformation laws.
`sphericalVector_t_mul` proves the left \(t\)-transformation law.
For `eq_mul_sphericalVector`, the Iwasawa decomposition on the base group and the
diagonal dichotomy reduce any function with these laws to its value at the identity.

## Provenance

The stabilizer calculation abstracts the second part of Proposition 3.2 and the
vector construction abstracts the unramified spherical vector used in Proposition
3.6 of D. Kazhdan and S. J. Patterson, *Towards a generalized Shimura
correspondence*, Advances in Mathematics 60 (1986), 161–234, §3. The model
isolates the hypotheses for those arguments from the choice of cocycle.
