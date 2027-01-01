# From rational to adelic orbital sums

`adelicPoisson` proves `AdelicPoissonStatement` for the two sides of
`factoredPoisson` with the given measures. This implements the regrouping by
adelic conjugacy preceding the character expansion in Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §10.9, p. 224.

## Equality of integrals

`exists_normOne_adjoint` uses `adelicPositiveDecompositionStatement` to write
a full adelic conjugator as a positive factor times a norm-one element. The
positive element comes from a central split torus, so `IsCentral.adjoint_eq`
removes it from the action on the Lie algebra.

To use `adelicOrbit`, first select the given rational vector as representative
of its own rational orbit and use `Quotient.out` elsewhere. `lieOrbit` applied
to this transversal gives integrability on its principal stabilizer quotient,
using integrability of the absolute theta sum. Translation by the norm-one
conjugator transports this integrability and equates the weighted terms.

`integral_eq_of_adelic` cancels the common rational covolume when finite,
using nonvanishing of the compatible quotient measure. For an infinite
covolume, `lieOrbital` rules out any nonzero value on either orbit since each
integral on the principal quotient converges absolutely. Thus both unweighted
integrals are zero in that case too.

## Counting and summing

`HasFactoredSum.adelic` applies this equality to each rational class and the
chosen representative of its adelic class. Regularity passes from the base to
both vectors by stable conjugacy. Restrict the summable family of unweighted
integrals to a fibre. It is constant there, so an infinite fibre forces the
constant to vanish. `HasSum.tsum_fiberwise` and `tsum_const` replace the inner
series by the sum of one integral per adelic class multiplied by `Nat.card`
of its fibre, preserving the sum. Substitution leaves the outer series with
its original base volumes. `integratedPoisson` supplies absolute theta
integrability on both sides, with the Fourier test again Schwartz–Bruhat by
`lieSchwartz`.
