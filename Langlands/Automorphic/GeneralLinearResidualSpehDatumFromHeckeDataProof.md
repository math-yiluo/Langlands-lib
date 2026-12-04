# Recovering the residual Speh datum from spherical Hecke data

`generalLinearResidualSpehDatumFromHeckeData` proves
`GeneralLinearResidualSpehDatumFromHeckeDataStatement`.

At almost every finite place the supplied datum has a spherical constituent
in its local normalized induction. The spherical spectrum of that constituent
is the sum of the spectra of the given blocks. The form realization embeds
the constituent into the subspace carrying the spherical Hecke character of
the summand. Evaluating the character on the standard double cosets therefore
recovers the standard scalars for the summed spectrum. The Speh Hecke premise
identifies the same scalars with the multiset obtained from the Speh twists.
The injectivity of the standard scalar system gives equality of the multisets.

The proof maps these two equal multisets to their Euler denominator
polynomials. The Euler-polynomial recovery theorem in
`Langlands.Automorphic.Unramified.cuspidalSpectralRigidity` identifies the
rank-tagged cuspidal classes by a reindexing. Mapping the multiset of all
indices along that equivalence gives the Speh datum equality, preserving
multiplicities.
