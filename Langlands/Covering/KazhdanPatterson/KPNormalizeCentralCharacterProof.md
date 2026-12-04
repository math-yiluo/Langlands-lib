# Determinant twists normalizing genuine central characters

`kpNormalizeCentralCharacter` proves `KPNormalizeCentralCharacterStatement`
at every universe `u`. For the tame parameter-\(c\) Kazhdan–Patterson cover
\(p : \widetilde G \to \mathrm{GL}_r(F)\), \(r > 0\), with normalized integral
splitting data \(D\), let \(\omega\) be a continuous genuine character of the
center \(Z_T\) of the covered diagonal torus that is unramified. The theorem
gives a continuous character \(\chi\) of \(F^\times\) such that
\(\omega_\chi(z) = \omega(z)\,\chi(\det p(z))\) is trivial on the elements of
the ambient center \(Z\) lying in the lifted integral subgroup, and has norm
one on \(Z\).

## Reduction to the cover

The private theorem `at_cover` proves `KPNormalizeCentralCharacterAtCover`
for any central \(\mu_n(F)\)-valued cocycle \(\sigma\) of \(\mathrm{GL}_r(F)\)
whose values on the diagonal torus are given by `torusPairing H c`, as soon
as \(r > 0\), \(n \neq 0\) in \(F\), and the pairing \(H\) satisfies

- skew symmetry: \(H(b, a) = H(a, b)^{-1}\);
- radical: \(H(a, b) = 1\) for all \(b\) exactly when \(a\) is an \(n\)-th power.

The theorem applies it to `steinbergKPCocycle`. The private theorem
`hilbertSymbol_laws` proves both laws for the Hilbert norm-residue pairing
and for its inverse. Skew symmetry is `KTheory.hilbertNormResidue_mul_swap`.
The radical comes from the injectivity of the pairing on
\(F^\times / F^{\times n}\) in `KTheory.hilbertNormResidue_localLaws`.

The target includes the tame hypothesis \(|n|_F = 1\) and forms the cocycle
from the Steinberg data. It takes the local splitting data \(D\), its
normalization `IsKPNormalizedIntegralSplitData` and the diagonal formula as
hypotheses. The cover-level proof uses those hypotheses and the nonvanishing
of \(n\) in \(F\). It does not use the tame hypothesis itself.

## Characters through the determinant

Write \(d = \det \circ p\) on the cover. It is surjective, since the section
value at \(\mathrm{diag}(a, 1, \dots, 1)\) has determinant \(a\)
(`coverDeterminant_surjective`). The private theorem
`exists_detCharacter_extend` takes an open subgroup \(U \le F^\times\), a
subgroup \(N\) of the cover and a character \(\theta\) of \(N\) that is
trivial on the elements \(x\) with \(d(x) \in U\). It gives a continuous
\(\chi\) with \(\chi(d(x)) = \theta(x)\) on \(N\) and \(\chi = 1\) on \(U\).

The preimage \(d^{-1}(U)\) contains every commutator because \(F^\times\) is
commutative. `CommutatorTwistModel.exists_extend_character` therefore
extends \(\theta\) to a character \(\psi\) of the cover trivial on
\(d^{-1}(U)\). Then \(\psi\) is trivial on \(\ker d\), so it descends along
the surjection \(d\) by `MonoidHom.liftOfSurjective`. The descended character
is trivial on \(U\). Its kernel is therefore open, and it is continuous by
`Langlands.Weil.continuous_of_open_kernel`.

Elements of \(Z\) project to scalar matrices (`σ.right_mem_center` and
`Matrix.GeneralLinearGroup.center_eq_range_scalar`). A scalar matrix is the
image of a singleton Levi element, so \(Z\) lies in the covered torus and
maps into \(Z_T\) (`ambientToTorusCenter`).

## First twist: triviality on the integral center

Let \(N = Z \cap \operatorname{range}(D.\mathrm{lift})\) and let \(\nu\) be the
restriction of \(\omega\) to \(N\). Take \(x \in N\) with \(d(x)\) in the
group of \(n\)-th powers `localFieldUnitPowers n hn`. By
`exists_scalar_power_of_mem_center_of_det`, \(p(x)\) is a scalar \(a\) with
\(a = b^n\). Write \(x = D.\mathrm{lift}(k)\), so \(k\) is the scalar matrix
\(a\). Since \(k\) is integral, \(\det k = a^r\) is a unit of the ring of
integers. The order map `Plancherel.fieldOrderUnits` to the torsion-free
group \(\mathbb Z\) has kernel the unit group, so \(a\) and then \(b\) are
units. The matrix \(k\) is the diagonal matrix of \(t^n\), where
\(t = (b, \dots, b)\). The diagonal normalization of \(D\) gives
\(D.\mathrm{lift}(k) = s(k)\) for the section \(s\) of the cover. Hence \(x\)
is the value of `kpTorusPowerSection` at \(t\), where the unramified
\(\omega\) is \(1\).

So \(\nu^{-1}\) is trivial on these \(x\), and `exists_detCharacter_extend`
gives a continuous \(\chi_0\) with \(\chi_0(d(x)) = \omega(x)^{-1}\) on \(N\).
The character \(\omega_0 = \omega \cdot (\chi_0 \circ d)\) is
therefore trivial on \(N\) (`IsKPNormalizedCentralCharacter`).

## Second twist: norm one on the ambient center

The unit group \(\mathcal O^\times\) is open, being a fiber of the locally
constant order map. Let \(z \in Z\) with \(d(z) \in \mathcal O^\times\). Then
\(p(z)\) is a scalar \(a\) with \(a^r \in \mathcal O^\times\), so \(a\) is a
unit. The scalar matrix \(a\) lies in the integral subgroup, the base of
\(D\). Let \(y = D.\mathrm{lift}(a)\) and \(b = z y^{-1}\). Then \(b\) lies in
the kernel of \(p\). This kernel is central (`ker_projection_le_center`) and
killed by \(n\) (`ker_projection_pow`). So \(y = b^{-1} z\) lies in \(N\) and
\(\omega_0(y) = 1\), while \(\omega_0(b)^n = 1\) gives \(|\omega_0(b)| = 1\).
Hence \(|\omega_0(z)| = 1\).

Let \(\mu\) be the inverse of the modulus \(z \mapsto |\omega_0(z)|\) on \(Z\),
built from `PositiveCharacter.normCharacter` and `positiveUnitsToComplex`.
It is trivial on the \(z\) with \(d(z) \in \mathcal O^\times\), and
`exists_detCharacter_extend` gives a continuous \(\chi_1\) with
\(\chi_1(d(z)) = |\omega_0(z)|^{-1}\) on \(Z\) and \(\chi_1 = 1\) on
\(\mathcal O^\times\).

## Conclusion

The product \(\chi = \chi_0 \chi_1\) is continuous. Let \(z \in N\), so
\(z = D.\mathrm{lift}(k)\) with \(k\) integral. Then \(d(z) = \det k\) is a
unit, so \(\chi_1(d(z)) = 1\) and \(\omega_\chi(z) = \omega_0(z) = 1\). On
\(Z\), \(\omega_\chi(z) = \omega_0(z)\,|\omega_0(z)|^{-1}\) has norm one.

Kazhdan and Patterson prove Lemma I.1.1 by expressing \(\omega\) on
\(Z \cap K^*\) as a character of integral scalar units. They extend a
character of the integral units of \(F\) to \(F^\times\), and leave
Corollary I.1.2 as clear. The Lean proof extends characters of subgroups of
the cover instead and descends them along the determinant.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
59 (1984), Lemma I.1.1 and Corollary I.1.2, printed pp. 59–60 (PDF
pp. 26–27). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

The singleton Levi embedding is `leviEmbedding_singletonLevi_eq_diagonalUnits`. [Root power characters](KPRootPowerCharacter.md)
