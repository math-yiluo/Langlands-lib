# Spherical Hecke data of the residual spectrum of `GL_n` from its local constituents

`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearResidualSpehHeckeDataReductionStatement.{uV}`
states that two propositions together imply
`GeneralLinearResidualSpehHeckeDataStatement.{uV}`. The two propositions are
`GeneralLinearL2SphericalHeckeCharacterStatement`, the spherical Hecke character of an
irreducible summand of `L²([GL_{r+1}])`, and `GeneralLinearResidualSpehConstituentStatement.{uV}`,
the local constituents of the residual spectrum at the unramified places. The carrier universe
`uV` of the cuspidal spectral presentations is arbitrary and is the same in the second hypothesis
and in the conclusion.

## Mathematical content

Let `P` be a noncuspidal irreducible summand of `L²([GL_{r+1}])`. The second hypothesis gives
`m > 1`, `d` with `m (d + 1) = r + 1`, a cuspidal realization `S` of `GL_{d+1}` trivial on the
positive split centre and a presentation `Q` of `S`. For almost every finite place `v`, it also
gives a spherical irreducible subquotient `A` of
`i(σ_v ‖det‖^{(m-1)/2}, …, σ_v ‖det‖^{(1-m)/2})` that embeds into the restriction of `P` to
`GL_{r+1}(F_v)`.

At such a place, outside the exceptional sets of `Q` and of its twists, the following facts give
the Hecke data.

- The twist of `σ_v` by `|det|^t` has Satake multiset that of `σ_v` scaled by `q_v ^ (-t)`.
- A spherical subquotient of a product of spherical blocks has the sum of their Satake
  multisets as its Satake multiset.
- On a spherical representation the standard Hecke operators act by the normalized scalars of
  its Satake multiset (Getz–Hahn, Proposition 7.1.2 and §7.2).

The spherical vectors of `A` map to nonzero spherical vectors of `P`, and the embedding commutes
with the Hecke action. The first hypothesis says that the Hecke algebra acts on all spherical
vectors of `P` by a single character. That character must therefore take the standard scalar
values of the multiset `∑_j q_v ^ (-((m + 1)/2 - (j + 1))) α_v`, where `α_v` is the spectrum
of `Q` at `v`. This is the conclusion of `GeneralLinearResidualSpehHeckeDataStatement`, with
the exceptional set of `Q` enlarged by `CuspidalSpectralPresentation.restrict`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`, Introduction and Théorème,
  pp. 605–606 (PDF pp. 2–3): `J(V)` is the unique irreducible quotient of `I(V, s)` at
  `s = ((m - 1)/2, …, (1 - m)/2)`.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, §10.8, pp. 289–290
  (PDF pp. 301–302), the unramified Euler factor
  `L(s, (σ, m)_v) = ∏_{i=1}^m L(s - i + (m + 1)/2, σ_v)`; Proposition 7.1.2, p. 184 (PDF
  p. 197), a spherical representation is determined by its Hecke character.
