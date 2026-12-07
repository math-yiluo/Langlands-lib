# The simple local trace formula for an elliptic pseudo-coefficient

Module `Langlands.BaseChange.EllipticPseudoCoefficientOrbital`, namespace
`Langlands.BaseChange`.

## Main result

`ellipticPseudoCoefficientOrbital : EllipticPseudoCoefficientOrbitalStatement.{u, uV}`.

The statement (module `Langlands.BaseChange.EllipticPseudoCoefficientOrbitalStatement`) says
the following. Let `F` be a nonarchimedean local field of characteristic zero, `0 < n`, and
`G = GL_n(F)` with its Borel σ-algebra and centre `Z`. Let `π` be an irreducible admissible
square-integrable representation of `G` with central character `χ`, let `μ` be a Haar measure
on `G`, and let `f` be a pseudo-coefficient of `π` (`IsPseudoCoefficient μ χ π hπ f`) whose
orbital integrals vanish off the elliptic set. Then for every Haar measure `μZ` on `Z`, every
regular elliptic `γ`, every right-invariant Haar measure `μγ` on the centralizer `G_γ`, every
measure `νγ` on `G_γ \ G` compatible with `μ` and `μγ`, and every value `θ` of the character
of `π` at `γ`, there is a real `c > 0` with

`∫ z, χ(z) * orbitalIntegral γ νγ (fun x => f (z * x)) ∂μZ = c * conj θ`.

This is the simple local trace formula of Henniart–Lemaire 2011, II.4.10, Lemme 1, in the form
of a `χ`-weighted central average of orbital integrals; Kazhdan 1986, Theorem K(b), is the
analogue for a group with compact centre, where no central average is needed.

## Proof

The proof is one application:

`ellipticPseudoCoefficientOrbital_of_existence ellipticOrbitalPseudoCoefficientExistence`.

- `ellipticOrbitalPseudoCoefficientExistence` (module
  `Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceProof`) proves
  `EllipticOrbitalPseudoCoefficientExistenceStatement`: `π` has some pseudo-coefficient `f₀`
  whose `χ`-weighted central averages of orbital integrals at regular elliptic `γ` are
  `c * conj θ` with `c > 0` (Henniart–Lemaire 2011, II.5.13 and II.5.14, Proposition 2).
- `ellipticPseudoCoefficientOrbital_of_existence` (module
  `Langlands.BaseChange.EllipticPseudoCoefficientOrbitalReduction`) derives the target from that
  statement. Two pseudo-coefficients `f` and `f₀` of `π` have the same `χ`-weighted central
  averages of orbital integrals at every regular semisimple element
  (`centralAverage_orbitalIntegral_eq_of_isPseudoCoefficient`, which rests on the density
  result of `Langlands.BaseChange.CentralCharacterOrbitalDensity`), so the identity for `f₀`
  transfers to `f` with the same constant `c`.

The hypothesis that the orbital integrals of `f` vanish off the elliptic set is not used.

## References

- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011), II.4.10, Lemme 1; II.5.13;
  II.5.14.
- D. Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), Theorem K.
