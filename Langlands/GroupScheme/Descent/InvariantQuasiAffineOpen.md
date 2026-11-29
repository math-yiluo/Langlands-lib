# Effective descent on invariant quasi-affine opens

Given a group-scheme Čech datum along a flat surjection between affine schemes,
let `W` be a quasi-affine open of its object scheme whose inverse images under
the two relation maps coincide. Transport along the datum from a point of `W`
to a specified new base coordinate lands again in `W`. Factoring through the
open immersion gives `restrictedTransport`. The diagonal and cocycle properties
follow from `Datum.move_self` and `Datum.move_move`.

`exists_quotient_of_invariant_isQuasiAffine` applies quasi-affine effectivity to
this restricted transport, giving a scheme with the indicated base change and
quotient projection. Two points of `W` that are endpoints of a relation arrow
have equal composites with the quotient projection because the transport
factors the arrow between them. Applying the construction to the whole object
scheme gives `nonempty_schemeSolution_of_isQuasiAffine`.

The quasi-affine descent used here follows the affine hull argument in Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), §6.1 Theorem 6(b), printed
p. 136. In §6.5 Theorem 1, printed pp. 160 and 162, it applies to
invariant quasi-affine opens. The literature ID is
`bosch-lutkebohmert-raynaud-1990-neron-models` and the retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
