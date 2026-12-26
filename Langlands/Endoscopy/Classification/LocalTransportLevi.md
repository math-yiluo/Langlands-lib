# Principal twisted transfer for a cut complex with arbitrary source

The module `Langlands.Endoscopy.Classification.LocalTransportLevi` states the principal case
of Xu's diagram (A.1) conditional on its Levi identities. The source of the cut complex can
be a mixed parameter. This is the form needed for Lemma 4.4.4(1) of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, pp. 89–91, in the application of §7.6, case (c).
The calculation comes from B. Xu, *On Mœglin's parametrization of Arthur packets for p-adic
quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), Appendix A, pp. 946–948, through
Proposition A.1.

## Coordinates of the comparison

For `Y : GLTransport D y x H`, the input representation and extension operator come from
`D.gl y`. `Y.inputTrace` and `Y.cuts` are both evaluated on twisted tests at `x`, with
the chart `Y.target` and the Haar measure of the same row at `x`. `GLTransport.cutTerm Y t`
evaluates the unsigned cut operator of the actual complex on the test in these coordinates.
For the standard degree $N$ of `x`, the sum defining `Y.cuts` uses the cuts $t$ fixed by
reflection, with sign
$(-1)^{\#\{j\in t\mid j\leq\operatorname{roots}(N)(j)\}}$.
The exponent counts the reflection orbits of cuts inside $t$, the split dimension
$\dim(A_P)_\theta$ in Xu's twisted sum for $\mathrm{GL}_N$.

## Levi identities

`TransportLevis Y` collects the data for standard parabolics `Std` on the endoscopic side,
with their split dimensions `rank`, their induction after Jacquet restriction `indJac`,
Levi tests, constant terms and Jacquet characters. For each stable cut it gives a finite
set `Weyl t` with `target t w` the corresponding standard parabolic, twisted Levi tests,
constant terms, a twisted Jacquet character and the Levi matching relations. These are
parameters. Realizing them as the parabolics, Weyl double cosets and operators in Xu's
calculation requires separate mathematical input.

For `L : TransportLevis Y`, `TransportXuStatement` assumes all six identities below.

* `L.TwistedInduction` evaluates each stable cut term by the twisted Jacquet character at
  the twisted constant term.
* `L.Induction` gives the corresponding van Dijk formula on connected tests for `indJac`.
* `L.Descent` makes constant terms of principal matching tests match for every Weyl index.
* `L.Jacquet` is the test form of (A.2)–(A.3). Whenever a finite virtual character transfers
  to `Y.inputTrace`, its Jacquet characters on matching Levi tests sum over the Weyl set to
  the twisted Jacquet character. This hypothesis quantifies over every such virtual
  character. Xu's diagram concerns stable distributions, so an application from the diagram
  must justify the identity on the indicated characters.
* `L.Signs` is the count in Proposition A.1. The sum over cuts of the twisted sign times
  the size of the fiber over a given standard parabolic $P'$ is $(-1)^{\dim A_{P'}}$.
* `L.Dual J` identifies the realization of `J` at the trivial component with the signed
  sum of the `indJac` characters on connected tests.

The conclusion `D.PrincipalAubert x J Y.inputTrace Y.cuts` says that for each such virtual
character, its dual evaluated on connected tests agrees with `Y.cuts` on matching twisted
tests. Neither a swap nor temperedness occurs among these hypotheses.

## Relation with the swap formulation

`PrincipalLevis` in `LocalAubertLevi` is indexed by `GLComparison D s H`, which requires
a swap `s` with a tempered original. `PrincipalLevis.toTransport` retains all of its fields
after applying `GLComparison.transport`. Both cut terms and all six predicates then agree
by definition. The proved implication `TransportXuStatement.principal` specializes the
transport statement to `PrincipalXuStatement` by this conversion.
