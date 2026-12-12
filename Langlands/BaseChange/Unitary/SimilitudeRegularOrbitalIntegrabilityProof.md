# Convergence of regular orbital integrals for unramified unitary similitudes

`unramifiedSimilitudeRegularOrbitalIntegrability D` proves the proposition
`UnramifiedSimilitudeRegularOrbitalIntegrability D` for every unramified similitude datum
`D : UnramifiedSimilitudeDatum F n`. It uses the module's local measurable-space and Borel
instances, as in the statement's module.

1. For a regular semisimple `x` in the base similitude group, the conjugacy class of `x` is
   closed (`SimilitudeModel.isClosed_range_conj`).
2. For `δ` in the upper similitude group whose ordered norm is regular semisimple, the twisted
   class `{g⁻¹ δ θ(g)}` is closed (`UnramifiedSimilitudeDatum.isClosed_range_twistedConj`).
   Here `θ = D.action` is continuous (`UnramifiedSimilitudeDatum.continuous_action`).

In both cases the similitude group is Hausdorff, locally compact and σ-compact by the instances
of `Langlands.BaseChange.Unitary.SimilitudeGroupTopology`. The Library lemma
`Langlands.TraceFormula.isClosedEmbedding_twistedOrbitFunction_id` therefore makes the orbit map
from the quotient by the (twisted) centralizer a closed embedding.

A quotient measure `ν` compatible with the Haar measures is regular (`IsCompatible.regular`),
hence finite on compact sets. A Schwartz–Bruhat function is continuous and compactly supported
(`SchwartzBruhat.continuous`, `SchwartzBruhat.hasCompactSupport`). The Library lemma
`Langlands.BaseChange.integrable_twistedOrbitFunction_of_isClosedEmbedding` then gives the
integrability of the (twisted) orbit function with respect to `ν`. The integrand is continuous
and compactly supported on the quotient, as the pullback of a compactly supported function
along a closed embedding.

The proof uses neither the invariant or stable trace formula nor any global comparison. The
only inputs are the local closedness results of
`Langlands.BaseChange.Unitary.SimilitudeRegularClosedOrbits`.

## Sources

- Kottwitz, *Harmonic Analysis on Reductive p-adic Groups and Lie Algebras*, in Arthur,
  Ellwood and Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*,
  Clay Mathematics Proceedings 4 (2005), §3.3, printed p. 408. For semisimple elements the
  orbital integral converges because the orbit is closed. The integrand is then a compactly
  supported function on the homogeneous space.
- Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120 (1989), Chapter 1, §2, printed p. 15. For a
  `σ`-semisimple element the twisted orbit is closed, so convergence of the twisted orbital
  integral is immediate.
