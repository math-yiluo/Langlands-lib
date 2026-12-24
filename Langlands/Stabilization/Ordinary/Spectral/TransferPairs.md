# Transfer of ambient test pairs

In the separation argument of Arthur, *A stable trace formula III*, §4,
pp. 43–61, one compares the effect of a multiplier on a test with its
effect after transfer. This module relates the transformations of actual
ambient tests to `Transport` in `MultiplierTransport` and `TransportAt` in
`LevelElimination`.

An `AmbientPair` consists of two projected tests for which there is an
ambient lift of the first at each component such that applying the given
operator before restriction and projection yields the second. Applying a
multiplier to a finite-level tuple gives such a pair by `adelic_transform`.
The definition permits the choice of lift to affect the output.

`TransferPairs` assumes the ordinary scalar law at nonnegative spectral
radii and the following property at each proper transfer. The two
transferred classes of an ambient pair have representatives that themselves
form an ambient pair for the operator of the pulled multiplier. The
representatives can depend on both tests. The analytic pullbacks are of
the kind defined in `CentralTransport`.

To construct `Transport` for a scalar function $b$, at a site with label
map $p$ take all pairs arising from a bounded smooth invariant multiplier
whose transform on labels equals $b\circ p$. The scalar law gives
`Realizes`. The pullback identity gives the required composed scalar at
the next site, and the matching hypothesis supplies representatives.
`TransferPairs.transports` applies this construction to the actual
finite-level transform. `eventually_transports` uses `eventually_input` to
choose a common enlarged level and original tuple for all multipliers.

Finally `TransferPairs.transportAt` uses `PlancherelControl` and the strip
property of the pullbacks to get a support bound for the original test.
Enlarging the strip preserves the bound, so it suffices to assume the
proper Levi estimate on all sufficiently wide strips. This proves the
restricted analytic input before imposing nullity on lower transfer kernels.
The ordinary scalar law, matching, Plancherel control and proper Levi
estimate remain hypotheses.
