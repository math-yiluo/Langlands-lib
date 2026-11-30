# Transport of an invariant ideal on the Čech relation

## Flat pullback of an ideal module

Let `I` be an ideal sheaf on a scheme `X` and let `f : Y → X` be a
morphism. The ideal module of `I` is the kernel of the structure map of
the closed subscheme `V(I)`. `idealPullbackInclusion I f` is the pullback
along `f` of its inclusion into the structure module, followed by the
identification of the pulled-back structure module with the structure
module of `Y`.

For flat `f`, `idealPullbackIso I f` identifies the pullback of the ideal
module of `I` with the ideal module of the pulled-back ideal `I.comap f`.
It is the flat base change of kernel modules along the pullback square of
`V(I.comap f) → V(I)` over `f`.
`idealPullbackIso_inclusion` states that it carries
`idealPullbackInclusion I f` to the inclusion of the ideal module of
`I.comap f`. Consequently `mono_idealPullbackInclusion` states that
`idealPullbackInclusion I f` is a monomorphism.

## The Čech relation of a descent datum

Let `p : S → B` be flat, let `G` be a group scheme over `S`, and let `D`
be a descent datum for `G` along `p`. Its relation scheme is the base
change of `G` along the first projection `S ×_B S → S`. The source
`D.source` is the projection to `G`, and the target `D.target` is the
overlap isomorphism followed by the projection to `G` over the second
factor. Both are flat, as base changes of the flat projections of
`S ×_B S`.

Let `J` be an ideal sheaf on `G` with `J.comap D.source = J.comap D.target`.

- `Datum.invariantIdealIso` identifies the pullbacks of the ideal module
  of `J` along `D.source` and along `D.target`. It is the composite of
  `idealPullbackIso` for the source, the equality of the two pulled-back
  ideals, and the inverse of `idealPullbackIso` for the target.
- `Datum.invariantIdealIso_inclusion` states that this identification
  carries `idealPullbackInclusion J D.target` to
  `idealPullbackInclusion J D.source`.
- For a morphism `r : T → relationScheme` with `r ≫ D.source = a` and
  `r ≫ D.target = b`, `Datum.idealTransportAlongArrow` is the pullback of
  `Datum.invariantIdealIso` along `r`, composed with the canonical
  identifications of iterated pullbacks. It identifies the pullbacks of
  the ideal module of `J` along `a` and along `b`.
  `Datum.idealTransportAlongArrow_inclusion` states that it carries the
  inclusion along `b` to the inclusion along `a`.
- `Datum.idealTransportAlongArrow_precompose` states that transport along
  `k ≫ r` is the pullback along `k` of transport along `r`, up to the
  canonical identifications of iterated pullbacks.
- `Datum.idealTransportAlongArrow_self` states that transport along an
  arrow whose source and target agree is the identity.
- `Datum.idealTransportAlongArrow_trans` states that, for three arrows
  from `a` to `b`, from `b` to `c` and from `a` to `c` on the same test
  scheme, the composite of the first two transports is the third.

For the last two laws, inclusions into the structure module detect
equality of the transports. On the diagonal over `G` the inclusion is
monic by `mono_idealPullbackInclusion`. On the scheme of composable
arrows the last endpoint is flat, so the corresponding inclusion is also
monic. Pulling the two checks back proves the laws on all test schemes.

This is the module identification belonging to an invariant divisor in
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of
Theorem 1 under condition (a), printed p. 160 (PDF p. 167). The literature
ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the file SHA-256
is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
