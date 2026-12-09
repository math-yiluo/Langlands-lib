# Transfer of the intertwining cocycle at regular parameters

The completed root ratio of Kazhdan and Patterson, *Metaplectic forms*
(1984), §II.1, p. 112, relates the normalized flat value to the continued
intertwining integral after the Iwasawa height has been removed. The ratio
for \(ab\) is the ratio for \(b\) times the ratio for \(a\) at the
Weyl-transported data. This follows by cancellation of opposite ordered
roots in the inversion products.

`IsKPNormalizedIntertwiningFamily.smul_flatValue` proves that a normalized
family commutes with complex scalar multiplication of a flat value in
the strip. The flat family through a scalar multiple is the scalar
multiple of the flat family. The integral commutes with this multiplication
in the dominant chamber, where the completed ratio identifies it with
the normalized value at regular parameters. Holomorphic uniqueness at
each cover point extends the equality across the convex strip.

The transfer theorem takes an admissible inducing character with real
exponent, a section and its flat family, and a normalized family. It also
takes root-power Hecke characters with reciprocal characters at opposite
ordered roots and a completed L-function for each of those characters.
The evaluation parameter must belong to the strip and its Weyl transform
under \(b\) must belong to the strip for the conjugate inducing data.
All shifted ordered-root values must be analytic and nonzero.

The theorem takes meromorphic continuations \(M_b\) and \(M_{ab}\) for the
original section and a meromorphic continuation \(Q\) for \(a\) applied to
the fixed intermediate section \(M_b(\nu)\). It assumes that \(M_b(\nu)\)
belongs to the conjugate section space and that
\(M_{ab}(\nu)=Q(b\nu)\) at a point in the three domains of holomorphy.
The Lean proof transports the completed data by \(b^{-1}\), applies the
continuation comparison three times and restores the Iwasawa height in
each equality. The scalar multiple \(R_b(\nu)M_b(\nu)\) gives the witness
for the conjugate section. Scalar linearity moves \(R_b(\nu)\) through
the outer normalized operator, and the ratio identity gives equality
with the normalized value for \(ab\).
