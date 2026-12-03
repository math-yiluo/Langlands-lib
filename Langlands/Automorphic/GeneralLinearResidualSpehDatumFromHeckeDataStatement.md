# Recovering the residual Speh datum from spherical Hecke data

`GeneralLinearResidualSpehDatumFromHeckeDataStatement` is the implication from
`GeneralLinearResidualSpehHeckeDataStatement.{0}` to
`GeneralLinearResidualSpehDatumStatement`. The premise gives a normalized cusp
and a Speh length, and compares their twists to the spherical Hecke character
of a noncuspidal discrete summand outside a finite set. The conclusion recovers
the cuspidal classes of each supplied finite inducing datum, with their
multiplicities and precise norm twists.

The local constituents of the supplied datum embed in the summand through the
form realization. At an unramified place the spherical Hecke character thereby
reads the summed spectrum of the supplied datum. Equality of the standard
Hecke scalars identifies this multiset with the Speh multiset from the premise.
The resulting equality of the summed Euler polynomials at almost every finite
place is the input for Jacquet–Shalika's recovery of the cuspidal classes.
This comparison uses the unramified Hecke data of Mœglin–Waldspurger §II.3.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
  École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
  SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
  Théorème (ii), p. 606 (PDF p. 3), and §II.3, pp. 647–649 (PDF pp. 44–46).
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of
  automorphic forms II*, Amer. J. Math. 103 (1981). `jacquet-shalika-1981-euler-ii`,
  SHA-256 `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
  Theorem (4.4), p. 809 (PDF p. 34).
