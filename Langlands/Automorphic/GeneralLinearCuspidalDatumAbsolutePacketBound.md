# The absolute packet of a section on adelic matrices is square integrable

Fix a number field \(F\) with compact adele quotient, a block shape of
\(\mathrm{GL}_n\) with blocks of sizes \(d_j + 1\) and block parabolic \(P\),
the height vector \(H\) and the central projection \(\mathrm{pr}\).

## Definitions

`cuspidalDatumAbsolutePacket d hd φ h` is the absolute packet
\[
  g \mapsto \sum_{c \in P(F)\backslash \mathrm{GL}_n(F)}
    |h(\mathrm{pr}\,H(c g))|\, |\varphi(c g)|
\]
on adelic matrices, with values in \([0, \infty]\).

## Results

- `cuspidalDatumAbsolutePacket_eq_nonnegativePeriodization`: suppose
  \(\varphi\) is left invariant under the rational points of the block
  parabolic. Then at the adelic matrix of a group-scheme point \(g\), the
  absolute packet is the ambient nonnegative periodization
  (`nonnegativePeriodization` over the rational image of the standard parabolic
  of the block index) of
  \(x \mapsto |\)`cuspidalDatumProfileSection d hd φ h x`\(|\). The two coset
  spaces are matched through `rationalSubgroupEquiv`. Representatives differ by
  rational parabolic points, which change neither \(\varphi\) nor the
  projected height (`cuspidalDatumCentreProjection_height_rational_mul`).
- `exists_rationalImage_eq_rational`: every rational point of the block
  parabolic is the adelic matrix of a point of the rational image of the
  standard parabolic of the block index.
- `IsCuspidalDatumSection.rational_parabolic_mul`: a section of a cuspidal
  datum (for realizations trivial on the split centres) is left invariant under
  the rational points of the block parabolic. This follows from the automorphy
  of the transported section (`IsCuspidalDatumSection.isAutomorphicOn`) and
  `isLeftInvariantUnder_rationalImage_of_le`.
- `CuspidalDatumAbsolutePacketSquareIntegrableStatement F d hd` (proved by
  `cuspidalDatumAbsolutePacketSquareIntegrable` and
  `lintegral_cuspidalDatumAbsolutePacket_sq_lt_top`): for \(n > 0\),
  realizations trivial on the split centres, a section \(\varphi\) and a smooth
  compactly supported profile \(h\),
  \[
    \int_{G(F)\backslash G(\mathbb A)^1}
      \Bigl(\sum_c |h(\mathrm{pr}\,H(cq))|\,|\varphi(cq)|\Bigr)^2 dq < \infty ,
  \]
  with the packet evaluated at representatives of the norm-one rational
  quotient. On norm-one points the ambient periodization equals the norm-one
  periodization (`nonnegativePeriodization_parabolic_normOne`). Its square
  integrability is `cuspidalDatumAbsolutePeriodizationSquareIntegrable`, with
  cuspidality along the block parabolic from
  `IsCuspidalDatumSection.isCuspidalAlong`.

This square-integrable absolute packet majorizes, after a right translation,
the error between a compact average of translated packets and its
approximation by finite combinations of packets.
