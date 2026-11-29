# Isobaric Hecke data of the residual spectrum of `GL_n` from its Speh form

`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearResidualIsobaricHeckeDataReductionStatement.{uV}`
states that `GeneralLinearResidualSpehHeckeDataStatement.{uV}` implies
`GeneralLinearResidualIsobaricHeckeDataStatement.{uV}`. The carrier universe `uV` of the
cuspidal spectral presentations is arbitrary and is the same in both propositions.

The hypothesis gives, for a noncuspidal irreducible summand `P` of `L²([GL_{r+1}])`, a
cuspidal realization `S` of `GL_{d+1}`, an integer `m > 1` with `m (d + 1) = r + 1` and the
normalized Satake data of `P` at almost every finite place as the sum of `m` scaled copies of
the spectrum of a presentation of `S`. The conclusion asks for isobaric data: a family of at
least two actual cuspidal classes of total rank `r + 1` with attached spectral systems, and a
system of rank `r + 1` that agrees off a finite set with their Euler polynomial product and
gives the spherical Hecke character of `P`.

## Mathematical source

Getz–Hahn, §10.8, give the Speh representation `(σ, m)` as the isobaric sum
`⊞_{i=1}^m (σ ⊗ |·|^((m + 1)/2 - i))`. The constituents are the determinant twists of `σ` by
the powers of the idele norm, each of rank `d`, with total rank `m d = n`. At an unramified
place the Satake parameters of `σ_v ⊗ |det|^t` are those of `σ_v` multiplied by `q_v ^ (-t)`.
The Euler denominator polynomial of the sum of the Satake multisets is the product of those of
the constituents. In the Library, the twist of a cuspidal realization by a Hecke character is
`CuspidalOperatorRealization.heckeDeterminantTwist`. The spectral system of the twisted
presentation is the old one scaled by the uniformizer values of the character, with the
exceptional set enlarged
(`CuspidalSpectralPresentation.heckeDeterminantTwist_spectralSystem`).

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, §10.8, pp. 289–290
  (PDF pp. 301–302): the isobaric description of `(σ, m)` and the displayed unramified Euler
  factors.
