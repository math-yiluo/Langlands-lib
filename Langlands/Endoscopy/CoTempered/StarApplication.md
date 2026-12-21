# Scalar induction and the refined diagram on one local system

`StarApplicationStatement` gives a conditional application of the scalar
calculation of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Corollary 6.5.2 and §7, to the scalar part of Theorem 1.10.5(2).

Fix the local system and group, `PacketInput`, `TemperedInput`, bijectivity
of the tempered pairings through the given degree, an assigned Aubert family,
packet coordinates and ground-compatible block models. Fix the standard
modules, a domain of marked local models and the set of Weil labels. The
following hypotheses describe the local realizations.

* `StarLocalModels` gives charts and their factor comparisons, normalized
  operators and residual scalars, the geometry of the swapped induction and
  its one-block reflection, and the `StandardRange` of the block catalog.
  It supplies `StarWeilCoordinates` at good inducing parameters in the
  domain, including the parity of lengths for equal Weil constituents.
  The Jacquet comparisons are `StarRowInputs` on `starScope`, which
  restricts the ambient keys to the co-tempered induction range.
* `StarPresentationInputs` gives inducing and standard module data,
  including the existence inputs, for each inducing occurrence of a
  realized one-block presentation in range. For a selection it supplies
  the refined diagram data for that paired operator. The selection belongs
  to the given domain in the good case. In the other case `StarDeletion`
  supplies the parameters of the removed blocks, the induction comparisons
  including the split-plane endpoint, and domain membership for the
  resulting good image.

`StarApplicationLemmas` collects the implications used for the catalog,
Jacquet induction, semisimplicity, refined diagram, occurrence tests and
maximal reduction. Under these hypotheses, each splitting of each realized
one-block presentation in range satisfies `Distinguished`. For every
co-tempered parameter of the given group the same operators satisfy
`Scalar`. These are statements about the selected summands and the scalar
action. The distributional identity is a separate question. This reduction
leaves the listed local realizations and component implications as hypotheses.
