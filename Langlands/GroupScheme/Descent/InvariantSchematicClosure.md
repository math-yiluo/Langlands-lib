# Invariant ideals from schematic closure

Let `p : S → B` be flat, `G` a group scheme over `S`, and `D` a Čech datum
on `G` for `p`, with source and target arrows from its relation scheme to
`G`. Let `W` be an open of `G` whose inclusion is quasi-compact. For an
ideal sheaf `I` on `W`, `I.map W.ι` is the ideal of the schematic closure
of the closed subscheme `V(I)` in `G`.

## Closure of an invariant ideal

`Datum.ideal_map_open_invariant` assumes that `W` is invariant, meaning
that its inverse images under the source and target arrows agree. It
also assumes that the pullbacks of `I` along the restrictions of the two
arrows over `W` agree. Then the closure ideal `I.map W.ι` has the same
pullback along the source and target arrows.

The source and target arrows are flat, as base changes of `p`. The
inclusion of the inverse image of `W` under each arrow is the base
change of the inclusion of `W` along that arrow. Paste this cartesian
square with the square of the closed subscheme of the pulled-back
ideal. Flat base change of kernel ideals then identifies the pullback
of the closure along each arrow with the closure, in the relation
scheme, of the pullback of `I` along the restricted arrow. These agree
by hypothesis.

## Closure of an ideal from the quotient

`InvariantOpenQuotient.closureIdeal` takes a cartesian quotient of the
invariant open `W` along `p`, as in `FpqcInvariantOpenQuotient`, and an
ideal `I` on the quotient. It pulls `I` back to `W` along the quotient
projection and takes the closure ideal in `G`.
`InvariantOpenQuotient.closureIdeal_invariant` states that the result
has the same pullback along the source and target arrows. The two
restricted arrows have equal composites with the quotient projection,
so their pullbacks of the ideal agree, and the previous theorem
applies.

This implements the schematic closure compatibility used for the
divisor in Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5,
proof of Theorem 1 under condition (a), printed p. 160 (PDF p. 167).
The literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the
file SHA-256 is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
