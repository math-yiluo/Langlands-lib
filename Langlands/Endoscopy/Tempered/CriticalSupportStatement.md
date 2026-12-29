# The supported local identity from expansions at a fixed degree

`CriticalSupportStatement` concerns one matched row in a domain of
globalizations for a local system. At the corresponding place it gives
`InducedLabels.Supported` for the specified packet, parameter and word.
The identity is on the original allowed packet tests, with the source
index in the operator sum. The representative of the lift must lie in
the connected group. In particular, the other component in the even
orthogonal case is outside the scope of this assertion.

The hypotheses retain the spectral stabilization, triplet descent,
Hecke constituent and realization hypotheses of
`CriticalExpansionStatement`. The supplementary and cofinal lemma
collections are supplied by `CriticalHeckeStatement`. The domain must
satisfy `Expansions` at
the chosen degree and the induction conclusions `Below` must hold
strictly below that degree. Membership of the row in this domain is
required. Neither membership for particular globalizations nor those
adelic inputs are consequences of this statement.

The local hypotheses are those for `ProjectedData.mk` with the following
specializations.

* `ResidualCharts` is required for the fixed proper Levi and set of
  allowed lengths. Its premise is that some length other than one is
  allowed. The residual character relations are conclusions of the
  lower degree argument.
* The Levi packet comparison uses the given Haar measures, external
  tensor realization, residual slot and general linear cycles, product
  identity and Jacquet conditions. The selected fixed classes satisfy
  the stated admissibility, genericity and source selection conditions.
  The copy count is `sourceIndex`.
* The two ordered packets are identified at the chosen data. The
  regular comparison uses their product measure and compatible
  averaging on the source and both factors. The target characters have
  weight one at the identity.
* The signs, global setting, simultaneous family, coordinate maps and
  lifts belong to the given row. The remaining localization condition
  requires the distinguished matching at normalization one, auxiliary
  detection and real localization for the indicated choices. The
  principal or companion comparison is derived for that very family.

This is an internal specialization of `CriticalExpansionStatement`,
`CriticalProjectionStatement` and `ProjectedSupportStatement`. The
critical cases are those of Arthur, *The Endoscopic Classification of
Representations* (2013), §6.4, pp. 330–332 and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §7.4, pp. 201–204. For the residual comparison and
connected restriction see Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Lemma 6.3.1(1), pp. 106–107 and Theorem
D.2.1 and Remark D.2.2, pp. 181–182.
