# Reduction of discrete cuspidal Hecke isolation for `GL_n`

`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearDiscreteCuspidalHeckeIsolationReductionStatement.{uV}`
states that `GeneralLinearResidualIsobaricHeckeDataStatement.{uV}` and
`CuspidalEulerConstituentRecoveryStatement.{0, uV}` imply
`GeneralLinearDiscreteCuspidalHeckeIsolationStatement`. The common factor universe `uV` is
arbitrary. The conclusion uses the complete canonical quotient and exact class relation of
the discrete Hecke isolation proposition, including existence of an `L²` class for each
form.

Mœglin–Waldspurger's theorem, in the split-centre formulation of Getz–Hahn §10.8, gives the
residual Hecke data as products of at least two cuspidal Euler polynomials. Jacquet–Shalika
recover all constituents, with multiplicities, from equality of these products away from a
finite set. This excludes residual summands with the same spherical Hecke character as a
single cuspidal realization. The singleton case of the same recovery identifies the
cuspidal operator classes. Cuspidal multiplicity one identifies the realizations in the
space of cusp forms, and hence the closures of their classes.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`, Théorème on p. 606
  (PDF p. 3).
- H. Jacquet and J. Shalika, *On Euler products and the classification of automorphic forms II*,
  Amer. J. Math. 103 (1981), 777–815. `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`, Theorem 4.4 and its proof
  on p. 809 (PDF p. 34), especially the passage from the block Satake classes to equality of
  the lists with multiplicities.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 9.7.3, pp. 265–266
  (PDF pp. 277–278), §10.8, pp. 289–290 (PDF pp. 301–302), and Theorem 11.4.3, p. 303
  (PDF p. 314).
