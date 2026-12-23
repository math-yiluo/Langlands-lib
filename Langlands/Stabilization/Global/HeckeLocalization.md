# Localization for ordinary and supplementary character sums

`HeckeLocalizationStatement` derives three consequences of the local
character formulas and the product argument of Arthur, *The endoscopic
classification of representations*, §3.5, pp. 158–164, especially
(3.5.8)–(3.5.12). In Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 98–100,
these are the two settings of Lemma 4.3.6 and Proposition 4.3.9.

For a localization `K`, `K.Comparison` collects the inputs for one set
of places.

* `OrbitalData` assumes global orbital product formulas, the unit and
  inactive identities, compatibility with restriction of the local
  transfer and stable rows, and compact coordinates on the ordinary
  targets. The source may be twisted.
* `SpectralProducts` assumes the character product formula on active
  indices and zero on the others for assembled tests.
* Each local expansion has a presentation by standard modules and
  lifted triples, with the individual character formula and finite
  classes. The common cuspidal images have separating multipliers in
  the sense of `LocalFamily.Expansion.Rows.Separates`.

The first conclusion is `K.Regular`. In particular the same assumptions
yield a uniform Hecke bound, the sections used to isolate finite lists
of traces and the triangular order on the local rows. `LocalizationLemmas`
lists the auxiliary results for this deduction.

The second conclusion applies to a bounded presentation `E` of a
spectral family, assuming regular localizations covering the indices of
`E.positive` and the product block results. It gives a positive orbit
block through each index on the family space of the spectral side.
Transport along `E.families` preserves the character evaluations.
This conclusion needs no condition on a distinguished member.

For the third conclusion suppose the selected place belongs to the
finite set. Whenever the distinguished datum is active, `MatchesAt`
requires for each supplementary label with nontrivial R-group element
an occurrence over the corresponding local datum. Triviality of its
orbit would put the supplementary lift in the central subgroup.
`LiftedTrace.Matches` requires a continuous linear equivalence identifying
the integrated actions and the lifts up to fixed scalars on the indicated
tests. Trace cyclicity and linearity then give an `AtLocalization` with
exactly the same `K`. These hypotheses concern individual representations
and their character expansions. They do not assume a same-degree
endoscopic character identity. The statement is conditional on the
existence of the indicated products and local models.
