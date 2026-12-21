# Elliptic character values and orthogonal weak lifts

For a fixed central character $\Omega$, `HasStarMultiplicityBound` is a
hypothesis about two weak lifts in the same automorphic Hilbert space.
Both have a nonzero local character at the normalized star of a regular
elliptic power at $b$. The first lifts at $a$ to the given cuspidal
component. The second has some lift at $a$ to an essentially
square-integrable ordinary representation. The hypothesis excludes
orthogonality of these subspaces. `HasStarMultiplicityBound.eq` then
identifies their indices in any one orthogonal sector expansion.

The condition is formulated here for use with elliptic tests. It is
motivated by character nonvanishing in Flicker–Kazhdan, *Metaplectic
correspondence* (1986), p. 80. This module does not prove the bound or
infer the existence of a square-integrable lift from nonvanishing.

Two implications allow one to use the bound.

* `elliptic_of_auxiliary_lift` starts from lifting to the given cuspidal
  component at a discrete series place. Uniqueness up to equivalence of
  its local realization identifies the ordinary representation with
  the auxiliary witness. Essential square integrability transfers across
  that equivalence.
* `star_of_elliptic` assumes unitarity of $\Omega$ and an elliptic
  component of a genuine discrete summand with this central action.
  `kpTraceIsotypic` gives unitarizability and genuineness on the local
  cover. Restriction of the global central action gives its central
  character. Apply `exists_kpEllipticIndicatorPair` to the singleton
  consisting of the given lift pair, using Haar measure on the cover.
  The indicator on the ordinary side has trace one and the transfer
  factor is nonzero. Thus `hasKPEllipticStarValue_of_trace` gives the
  desired character value for the covering representation.
