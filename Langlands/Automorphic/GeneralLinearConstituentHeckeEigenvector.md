# Spherical eigenvectors supplied by a finite induced constituent

At a good finite place the supplied induced constituent has a nonzero
spherical vector. Its unramified spectrum is the sum of those of the
inducing blocks, by the unramified computation for normalized product
induction. The given local embedding and the form realization carry
this vector into the canonical \(L^2\) summand. Injectivity preserves
nonvanishing, and naturality of the spherical Hecke action preserves
each of the standard Hecke eigenvalues.

`IsCanonicalL2SummandRealization.eventually_hasStandardHeckeEigenvector`
applies this construction outside the exceptional set in the
induced-constituent assertion and the exceptional sets of the inducing
spectral systems. It gives the same summed Satake multiset as the
finite-place cuspidal datum. The resulting eigenvector can depend
on the place.

This is the unramified constituent calculation used in Getz–Hahn,
*An Introduction to Automorphic Representations*, Theorem 10.7.1 and
the discussion following it, pp. 286–287
(`getz-hahn-2024-automorphic-representations`). It applies to the
finite constituents in the spectral analysis of the residual spectrum.
