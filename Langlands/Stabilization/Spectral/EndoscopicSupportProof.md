# Passing between projected stability and global stable support

`endoscopicSupport` proves `EndoscopicSupportStatement`. It combines the
two parts of the corollary in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, volume II, X.5.5, pp. 1213–1214. The module
imports the proofs `stableTraceBasis` of `StableTraceBasisStatement` and
`stableParts` of `StablePartsStatement`. Through them it also uses
`adelicTraceBases`, which proves `AdelicTraceBasesStatement`.

## Three auxiliary lemmas

* `AdelicTwist.Stability.nullTests_mono`: if $V\subseteq W$, every null
  product at $V$ is also a null product at $W$. At each new place of
  $W\setminus V$, adjoin the characteristic function of the prescribed
  compact subgroup $K_p$. If the old outside unit condition holds at $x$,
  all new factors equal one and the two products agree. If it fails at a
  place of $W$, the new factor there vanishes. If it fails outside $W$,
  both sides are zero. The original null factor is unchanged.
* `AdelicSpectrum.UnramifiedOff.mono`: if all constituents with nonzero
  coefficient are unramified off $V$ and $V\subseteq W$, they are
  unramified off $W$. The same fixed vector works, because the outside
  subgroup for $W$ has trivial components at the added places.
* `AdelicSpectrum.EndoscopicBasis.trace_coeff`: for $V$ containing the
  ramified places, `adelicTraceBases` restricts the coefficients to the
  irreducible indices with the given labels. The finiteness condition
  X.5.3(iv), `FiniteAtLabel`, makes them finite at each displayed type.
  The expansion laws `toStandard` and `toEndoscopic` of the two changes of
  basis preserve this finiteness and the trace. `trace_part` identifies the
  original sum over irreducibles with the trace of the projected part. So
  `coeff a` is finite at each displayed type and its trace in the
  endoscopic basis is the trace of `part a V ν c`.

## The projected equivalence

Fix $V\supseteq$ `ram`, labels $\nu,c$ and a basis `X`. Unpack the
realization of `X`: the endoscopic tests are `tests L Q` for an orthogonal
basis `Q`, with the product formula and the cuspidal hypotheses
`CuspLifts`. Rewriting the projected trace by `trace_coeff`, the claim is
an instance of `stableTraceBasis` for the coefficients `coeff a`.

## The global criterion

Let $W\supseteq$ `ram` be a common set off which all constituents with
nonzero coefficient are unramified.

* If the semi-finite trace is stable, take $V\supseteq W$. The constituents
  are unramified off $V$ by `UnramifiedOff.mono`. The first part of
  `stableParts` at $V$ then gives stability of every projected trace. It
  uses the detection, multiplier and outside insertion hypotheses at $V$.
  The projected equivalence turns this into stable support of every
  expansion.
* Conversely, suppose all expansions at sets containing $W$ have stable
  support. Semi-finiteness is a hypothesis. For stability at an arbitrary
  $V\supseteq$ `ram`, which may omit places of $W$, work at $W\cup V$. By
  the projected equivalence every projected trace at $W\cup V$ is stable.
  The reassembly part of `stableParts` at $W\cup V$ makes the original
  trace stable there. Its premise that the constituents are unramified
  off $W\cup V$ again comes from `UnramifiedOff.mono`. A null product at $V$ is a null product at
  $W\cup V$ by `nullTests_mono`, so the trace vanishes on it.
